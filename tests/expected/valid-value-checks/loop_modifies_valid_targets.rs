// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z loop-contracts -Z valid-value-checks -Z unstable-options --cbmc-args --object-bits 8

//! Checks that `loop_modifies` targets keep valid values, and that invalid values are reported.

#![feature(proc_macro_hygiene)]
#![feature(stmt_expr_attributes)]

#[derive(Clone, Copy, PartialEq)]
struct Flag(bool);

#[kani::proof]
fn check_copy_into_array() {
    let src = [Flag(true); 2];
    let mut buf = [Flag(false); 2];
    let mut i: usize = 0;
    #[kani::loop_invariant(i <= 2)]
    #[kani::loop_modifies(&i, &buf)]
    while i < 2 {
        unsafe { std::ptr::copy_nonoverlapping(&src[i], &mut buf[i], 1) };
        assert!(buf[i].0);
        i += 1;
    }
}

#[kani::proof]
fn check_copy_bytes_in_loop() {
    let src = [7u8; 2];
    let mut buf = [0u8; 2];
    let mut i: usize = 0;
    #[kani::loop_invariant(i <= 2)]
    #[kani::loop_modifies(&i, &buf)]
    while i < 2 {
        unsafe { std::ptr::copy_nonoverlapping(&src[i], &mut buf[i], 1) };
        assert_eq!(buf[i], 7);
        i += 1;
    }
}

#[kani::proof]
fn check_rotate_slice() {
    let mut buf = [Flag(false), Flag(true)];
    let slots = std::ptr::slice_from_raw_parts(buf.as_ptr(), buf.len());
    let mut i: usize = 1;
    #[kani::loop_invariant(i >= 1 && i <= 2)]
    #[kani::loop_modifies(&i, slots)]
    while i < 2 {
        let previous = buf[i - 1];
        unsafe { std::ptr::copy_nonoverlapping(&previous, buf.as_mut_ptr().add(i), 1) };
        i += 1;
    }
    let _last = buf[1];
}

struct Hole<'a> {
    data: &'a mut [Flag],
    elt: Flag,
    pos: usize,
}

#[kani::proof]
fn check_hole_like() {
    let mut data = [Flag(true); 2];
    let mut hole = Hole { data: &mut data, elt: Flag(false), pos: 1 };
    #[kani::loop_invariant(hole.pos <= 1)]
    #[kani::loop_modifies(&hole.pos, &hole.elt, &*hole.data)]
    while hole.pos > 0 {
        let ptr = hole.data.as_mut_ptr();
        unsafe { std::ptr::copy_nonoverlapping(ptr.add(hole.pos - 1), ptr.add(hole.pos), 1) };
        hole.elt = hole.data[hole.pos];
        hole.pos -= 1;
    }
}

#[kani::proof]
fn check_bytes_are_unconstrained() {
    let mut buf = [0u8; 2];
    let mut i: usize = 0;
    let mut seen_large = false;
    #[kani::loop_invariant(i <= 2)]
    #[kani::loop_modifies(&i, &buf, &seen_large)]
    while i < 2 {
        seen_large = buf[i] > 1;
        buf[i] = 2;
        i += 1;
    }
    kani::cover!(seen_large);
}

#[kani::proof]
fn check_invalid_byte_left_by_iteration() {
    let mut buf = [Flag(false); 2];
    let mut i: usize = 0;
    #[kani::loop_invariant(i <= 2)]
    #[kani::loop_modifies(&i, &buf)]
    while i < 2 {
        // ~ERROR: the iteration leaves 2 in `buf`, which the invariant rejects.
        unsafe { std::ptr::write_bytes(&mut buf[i] as *mut Flag as *mut u8, 2, 1) };
        i += 1;
    }
}

#[kani::proof]
fn check_invalid_byte_left_in_slice() {
    let mut buf = [Flag(false); 2];
    let slots: &mut [Flag] = &mut buf[..];
    let mut i: usize = 0;
    #[kani::loop_invariant(i <= 2)]
    #[kani::loop_modifies(&i, &*slots)]
    while i < 2 {
        // ~ERROR: the iteration leaves 2 in `slots`, which the invariant rejects.
        unsafe { std::ptr::write_bytes(&mut slots[i] as *mut Flag as *mut u8, 2, 1) };
        i += 1;
    }
}

#[kani::proof]
fn check_invalid_byte_left_in_value() {
    let mut flag = Flag(false);
    let mut i: usize = 0;
    #[kani::loop_invariant(i <= 2)]
    #[kani::loop_modifies(&i, &flag)]
    while i < 2 {
        // ~ERROR: the iteration leaves 2 in `flag`, which the invariant rejects.
        unsafe { std::ptr::write_bytes(&mut flag as *mut Flag as *mut u8, 2, 1) };
        i += 1;
    }
}

#[kani::proof]
fn check_invalid_byte_before_loop() {
    let mut buf = [Flag(false); 2];
    let slots = std::ptr::slice_from_raw_parts(buf.as_ptr(), buf.len());
    // 3 is not a valid `bool`, but it is never read, so it is not reported.
    unsafe { std::ptr::write_bytes(buf.as_mut_ptr() as *mut u8, 3, 1) };
    let mut i: usize = 1;
    #[kani::loop_invariant(i >= 1 && i <= 2)]
    #[kani::loop_modifies(&i, slots)]
    while i < 2 {
        buf[i] = Flag(true);
        i += 1;
    }
}

#[kani::proof]
fn check_invalid_byte_before_loop_read_after() {
    let mut buf = [Flag(false); 2];
    let slots = std::ptr::slice_from_raw_parts(buf.as_ptr(), buf.len());
    unsafe { std::ptr::write_bytes(buf.as_mut_ptr() as *mut u8, 3, 1) };
    let mut i: usize = 1;
    #[kani::loop_invariant(i >= 1 && i <= 2)]
    #[kani::loop_modifies(&i, slots)]
    while i < 2 {
        buf[i] = Flag(true);
        i += 1;
    }
    let _first = buf[0]; // ~ERROR: 3 is not a valid `bool`.
}

#[kani::proof]
fn check_invalid_byte_read_in_iteration() {
    let mut buf = [Flag(false); 2];
    let mut i: usize = 0;
    #[kani::loop_invariant(i <= 2)]
    #[kani::loop_modifies(&i, &buf)]
    while i < 2 {
        buf[i] = Flag(true);
        unsafe { std::ptr::write_bytes(&mut buf[i] as *mut Flag as *mut u8, 2, 1) };
        let _f = buf[i]; // ~ERROR: 2 is not a valid `bool`.
        buf[i] = Flag(false);
        i += 1;
    }
}

#[kani::proof]
fn check_invalid_byte_copied_in_iteration() {
    let src: u8 = 2;
    let mut buf = [Flag(false); 2];
    let mut i: usize = 0;
    #[kani::loop_invariant(i <= 2)]
    #[kani::loop_modifies(&i, &buf)]
    while i < 2 {
        // ~ERROR: the copy leaves 2 in `buf`, which the invariant rejects.
        unsafe { std::ptr::copy_nonoverlapping(&src as *const u8 as *const Flag, &mut buf[i], 1) };
        i += 1;
    }
}

#[kani::proof]
fn check_swap_valid_values() {
    let mut buf = [Flag(false), Flag(true)];
    let mut i: usize = 0;
    #[kani::loop_invariant(i <= 2)]
    #[kani::loop_modifies(&i, &buf)]
    while i < 2 {
        unsafe { std::ptr::swap(buf.as_mut_ptr(), buf.as_mut_ptr().add(1)) };
        i += 1;
    }
    let _first = buf[0];
}

#[kani::proof]
fn check_swap_invalid_byte_read_after() {
    let mut buf = [Flag(false), Flag(true)];
    let slots = std::ptr::slice_from_raw_parts(buf.as_ptr(), buf.len());
    unsafe { std::ptr::write_bytes(buf.as_mut_ptr() as *mut u8, 3, 1) };
    let mut i: usize = 0;
    #[kani::loop_invariant(i <= 2)]
    #[kani::loop_modifies(&i, slots)]
    while i < 2 {
        unsafe { std::ptr::swap(buf.as_mut_ptr(), buf.as_mut_ptr().add(1)) };
        i += 1;
    }
    let _first = buf[0]; // ~ERROR: 3 may have been swapped back, and is not a valid `bool`.
}

#[kani::proof]
fn check_nested_loops() {
    let mut buf = [Flag(false); 2];
    let mut i: usize = 0;
    #[kani::loop_invariant(i <= 2)]
    #[kani::loop_modifies(&i, &buf)]
    while i < 2 {
        let mut j: usize = 0;
        #[kani::loop_invariant(j <= 2)]
        #[kani::loop_modifies(&j, &buf)]
        while j < 2 {
            buf[j] = Flag(i == j);
            j += 1;
        }
        i += 1;
    }
    let _last = buf[1];
}

#[kani::proof]
fn check_nested_loops_invalid_byte() {
    let mut buf = [Flag(false); 2];
    let mut i: usize = 0;
    #[kani::loop_invariant(i <= 2)]
    #[kani::loop_modifies(&i, &buf)]
    while i < 2 {
        let mut j: usize = 0;
        #[kani::loop_invariant(j <= 2)]
        #[kani::loop_modifies(&j, &buf)]
        while j < 2 {
            // ~ERROR: the inner iteration leaves 2 in `buf`, which the invariant rejects.
            unsafe { std::ptr::write_bytes(&mut buf[j] as *mut Flag as *mut u8, 2, 1) };
            j += 1;
        }
        i += 1;
    }
}

#[kani::proof]
fn check_char_target() {
    let mut buf = ['a'; 2];
    let mut i: usize = 0;
    #[kani::loop_invariant(i <= 2)]
    #[kani::loop_modifies(&i, &buf)]
    while i < 2 {
        buf[i] = '\u{10FFFF}';
        i += 1;
    }
    let _last = buf[1];
}

#[kani::proof]
fn check_char_target_invalid_byte() {
    let mut buf = ['a'; 2];
    let mut i: usize = 0;
    #[kani::loop_invariant(i <= 2)]
    #[kani::loop_modifies(&i, &buf)]
    while i < 2 {
        // ~ERROR: 0x11 in the third byte makes the `char` larger than `char::MAX`.
        unsafe { std::ptr::write_bytes((&mut buf[i] as *mut char as *mut u8).add(2), 0x11, 1) };
        i += 1;
    }
}
