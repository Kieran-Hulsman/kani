// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

// State for `-Z valid-value-checks`: which bytes may have been written without a type check.
// For full documentation, see the usage of `kani_core::kani_valid_value!(std);` in
// library/kani_core/src/lib.rs.

// Definitions in this module are not meant to be visible to the end user, only the compiler.
#![allow(dead_code)]

#[macro_export]
#[allow(clippy::crate_in_macro_def)]
macro_rules! kani_valid_value {
    ($core:path) => {
        /// The byte the checks track, chosen nondeterministically when the harness starts, and
        /// whether its last write was untyped: a write of raw bytes (`write_bytes`, a copy) or a
        /// store of a type without validity requirements through a pointer. A typed read that
        /// covers the tracked byte checks the value it reads only if that byte was written
        /// untyped, so that writing bytes that are invalid for a type is only reported when they
        /// are read as that type, as the language specifies.
        struct UntypedWriteState {
            initialized: bool,
            tracked_object_id: usize,
            tracked_offset: usize,
            untyped: bool,
            loop_targets_havocked: bool,
        }

        // Identified by its `fn_marker`, as `MEM_INIT_STATE` is.
        #[kanitool::fn_marker = "KaniUntypedWriteState"]
        static mut UNTYPED_WRITE_STATE: UntypedWriteState = UntypedWriteState {
            initialized: false,
            tracked_object_id: 0,
            tracked_offset: 0,
            untyped: false,
            loop_targets_havocked: false,
        };

        // Written where the tracked byte is, so loops without `loop_modifies` reject its updates.
        #[kanitool::fn_marker = "KaniTrackedByteWritten"]
        static mut TRACKED_BYTE_WRITTEN: bool = false;

        /// Choose the tracked byte, where the harness starts. A harness is an ordinary function
        /// that another harness can call, so only the first call chooses it: a later one would
        /// forget the untyped writes made before it.
        #[kanitool::fn_marker = "InitializeUntypedWriteStateModel"]
        fn initialize_untyped_write_state() {
            if unsafe { !UNTYPED_WRITE_STATE.initialized } {
                write_untyped_write_state(super::any(), super::any());
            }
        }

        /// Record whether the `count` values of `elem_size` bytes at `ptr` were written untyped.
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "SetUntypedWriteModel"]
        fn set_untyped_write<T: ?Sized>(
            ptr: *const T,
            count: usize,
            elem_size: usize,
            untyped: bool,
        ) {
            let (ptr, _) = ptr.to_raw_parts();
            let ptr = ptr as *const u8;
            let obj = super::mem::pointer_object(ptr);
            let offset = super::mem::pointer_offset(ptr);
            unsafe {
                if UNTYPED_WRITE_STATE.tracked_object_id == obj
                    && UNTYPED_WRITE_STATE.tracked_offset >= offset
                    && UNTYPED_WRITE_STATE.tracked_offset - offset < count.saturating_mul(elem_size)
                {
                    TRACKED_BYTE_WRITTEN = true;
                    write_untyped_flag(untyped);
                }
            }
        }

        /// Offset of the tracked byte in `size` bytes at `ptr` if it's untyped, else `usize::MAX`.
        #[inline(never)]
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "UntypedWriteOffsetModel"]
        // Loop invariants call this too, so a `__VERIFIER_` name keeps CBMC from instrumenting it.
        #[unsafe(export_name = "__VERIFIER_kani_valid_value_untyped_write_offset")]
        fn untyped_write_offset(ptr: *const u8, size: usize) -> usize {
            if unsafe { !UNTYPED_WRITE_STATE.untyped } {
                return usize::MAX;
            }
            tracked_offset_in(ptr, size)
        }

        /// Offset of the tracked byte in `size` bytes at `ptr`, else `usize::MAX`.
        #[inline(never)]
        #[kanitool::disable_checks(pointer)]
        // Loop invariants call this too, so a `__VERIFIER_` name keeps CBMC from instrumenting it.
        #[unsafe(export_name = "__VERIFIER_kani_valid_value_tracked_offset_in")]
        fn tracked_offset_in(ptr: *const u8, size: usize) -> usize {
            let obj = super::mem::pointer_object(ptr);
            let offset = super::mem::pointer_offset(ptr);
            let (tracked_obj, tracked) = unsafe {
                (UNTYPED_WRITE_STATE.tracked_object_id, UNTYPED_WRITE_STATE.tracked_offset)
            };
            // An intrinsic, not a call, which an invariant would pass a guessed write-set argument.
            let in_value = core::intrinsics::wrapping_sub(tracked, offset);
            if tracked_obj == obj && tracked >= offset && in_value < size {
                in_value
            } else {
                usize::MAX
            }
        }

        /// Record a raw copy (or swap) of `count` values from `src` to `dst`.
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "CopyUntypedWriteModel"]
        fn copy_untyped_write<T: ?Sized>(
            src: *const T,
            dst: *const T,
            count: usize,
            elem_size: usize,
            swap: bool,
        ) {
            let size = count.saturating_mul(elem_size);
            let (src, _) = src.to_raw_parts();
            let (dst, _) = dst.to_raw_parts();
            let (src, dst) = (src as *const u8, dst as *const u8);
            let in_src = Some(tracked_offset_in(src, size)).filter(|&offset| offset != usize::MAX);
            let in_dst = Some(tracked_offset_in(dst, size)).filter(|&offset| offset != usize::MAX);
            if in_dst.is_some() {
                unsafe { TRACKED_BYTE_WRITTEN = true };
            }
            let (from, to) = match (in_src, in_dst) {
                (Some(offset), _) => (Some(offset), dst),
                (None, Some(offset)) if swap => (Some(offset), src),
                _ => (None, dst),
            };
            match from {
                Some(offset) if super::any::<bool>() => {
                    write_untyped_write_state(
                        super::mem::pointer_object(to),
                        super::mem::pointer_offset(to) + offset,
                    );
                    write_untyped_flag(true);
                }
                Some(_) if swap => super::assume(false),
                _ if in_dst.is_some() => super::assume(false),
                _ => {}
            }
        }

        /// Whether the `loop_modifies` target is valid at the tracked byte, if it was on entry.
        #[kanitool::fn_marker = "LoopTargetValidIntrinsic"]
        #[inline(never)]
        #[doc(hidden)]
        pub fn loop_target_holds_valid_value<T: ?Sized>(
            _target: *const T,
            _entry_valid: bool,
        ) -> bool {
            super::kani_intrinsic()
        }

        /// Whether the `loop_modifies` target is valid at the tracked byte when its loop starts.
        #[kanitool::fn_marker = "LoopTargetEntryIntrinsic"]
        #[inline(never)]
        #[doc(hidden)]
        pub const fn loop_target_was_valid<T: ?Sized>(_target: *const T) -> bool {
            true
        }

        #[kanitool::fn_marker = "LoopTargetValidModel"]
        fn loop_target_values_are_valid<T>(
            values: *const [T],
            size: usize,
            entry_valid: bool,
        ) -> bool {
            write_loop_targets_havocked();
            let valid = tracked_value_is_valid::<T, true>(values, size);
            valid || !entry_valid
        }

        #[kanitool::fn_marker = "LoopTargetEntryModel"]
        fn loop_target_values_were_valid<T>(values: *const [T], size: usize) -> bool {
            tracked_value_is_valid::<T, false>(values, size)
        }

        /// Whether the tracked byte's value is valid (`IN_INVARIANT`: CBMC skips invariants).
        #[kanitool::disable_checks(pointer)]
        fn tracked_value_is_valid<T, const IN_INVARIANT: bool>(
            values: *const [T],
            size: usize,
        ) -> bool {
            let elem_size = const { core::mem::size_of::<T>() };
            if elem_size == 0 {
                return true;
            }
            match tracked_offset_in(values as *const u8, size) {
                usize::MAX => true,
                offset => {
                    if IN_INVARIANT {
                        write_untyped_flag(true);
                    }
                    let elem = unsafe { &raw const (*values)[offset / elem_size] };
                    let in_elem = offset % elem_size;
                    unsafe { super::mem::has_valid_value_at::<T, IN_INVARIANT>(elem, in_elem) }
                }
            }
        }

        /// The model for other types, which assumes nothing about the value.
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "LoopTargetValidOtherModel"]
        fn loop_target_is_marked(ptr: *const u8) -> bool {
            write_loop_targets_havocked();
            let obj = super::mem::pointer_object(ptr);
            if unsafe { UNTYPED_WRITE_STATE.tracked_object_id } == obj {
                write_untyped_flag(true);
            }
            true
        }

        /// What a read must check: all of it (`usize::MAX - 1`), or after a loop, the tracked byte.
        #[inline(never)]
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "CheckedOffsetModel"]
        // Loop invariants call this too, so a `__VERIFIER_` name keeps CBMC from instrumenting it.
        #[unsafe(export_name = "__VERIFIER_kani_valid_value_checked_offset")]
        fn checked_offset(ptr: *const u8, size: usize) -> usize {
            if unsafe { UNTYPED_WRITE_STATE.loop_targets_havocked } {
                tracked_offset_in(ptr, size)
            } else {
                usize::MAX - 1
            }
        }

        #[inline(never)]
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "WriteUntypedWriteStateModel"]
        // This state is internal, so a `__VERIFIER_` name keeps it out of write-set checks.
        #[unsafe(export_name = "__VERIFIER_kani_valid_value_write_state")]
        fn write_untyped_write_state(tracked_object_id: usize, tracked_offset: usize) {
            unsafe {
                UNTYPED_WRITE_STATE.initialized = true;
                UNTYPED_WRITE_STATE.tracked_object_id = tracked_object_id;
                UNTYPED_WRITE_STATE.tracked_offset = tracked_offset;
                UNTYPED_WRITE_STATE.untyped = false;
            }
        }

        #[inline(never)]
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "WriteUntypedWriteFlagModel"]
        // This state is internal, so a `__VERIFIER_` name keeps it out of write-set checks.
        #[unsafe(export_name = "__VERIFIER_kani_valid_value_write_untyped")]
        fn write_untyped_flag(untyped: bool) {
            unsafe {
                UNTYPED_WRITE_STATE.untyped = untyped;
            }
        }

        #[inline(never)]
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "WriteLoopTargetsHavockedModel"]
        // This state is internal, so a `__VERIFIER_` name keeps it out of write-set checks.
        #[unsafe(export_name = "__VERIFIER_kani_valid_value_write_loop_targets_havocked")]
        fn write_loop_targets_havocked() {
            unsafe {
                UNTYPED_WRITE_STATE.loop_targets_havocked = true;
            }
        }
    };
}
