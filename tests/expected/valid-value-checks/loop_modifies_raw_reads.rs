// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z loop-contracts -Z valid-value-checks

//! Checks that raw-pointer reads after a loop contract still report invalid values.

#![feature(proc_macro_hygiene)]
#![feature(stmt_expr_attributes)]

fn contracted_loop() {
    let mut i: usize = 0;
    #[kani::loop_invariant(i <= 2)]
    #[kani::loop_modifies(&i)]
    while i < 2 {
        i += 1;
    }
}

fn read_as_bool(byte: *const u8) -> bool {
    unsafe { *(byte as *const bool) }
}

fn read_as_nonzero(flag: *const bool) -> u8 {
    unsafe { (*(flag as *const std::num::NonZeroU8)).get() }
}

#[kani::proof]
fn check_valid_local_after_loop() {
    let byte: u8 = 1;
    contracted_loop();
    assert!(read_as_bool(&raw const byte));
}

#[kani::proof]
fn check_invalid_local_after_loop() {
    let byte: u8 = 2;
    contracted_loop();
    let _ = read_as_bool(&raw const byte); // ~ERROR: 2 is not a valid `bool`.
}

struct Mixed {
    byte: u8,
    flag: bool,
}

#[kani::proof]
fn check_valid_field_after_loop() {
    let mixed = Mixed { byte: 0, flag: true };
    contracted_loop();
    assert!(!read_as_bool(&raw const mixed.byte));
    assert!(mixed.flag);
}

#[kani::proof]
fn check_invalid_bool_as_nonzero_after_loop() {
    let flag = false;
    contracted_loop();
    let _ = read_as_nonzero(&raw const flag); // ~ERROR: 0 is not a valid `NonZeroU8`.
}

#[kani::proof]
fn check_invalid_after_typed_read_after_loop() {
    let flag = false;
    contracted_loop();
    let reference = &flag;
    assert!(!*reference);
    let _ = read_as_nonzero(&raw const flag); // ~ERROR: 0 is not a valid `NonZeroU8`.
}

#[kani::proof]
fn check_invalid_field_after_loop() {
    let mixed = Mixed { byte: 3, flag: true };
    contracted_loop();
    let _ = read_as_bool(&raw const mixed.byte); // ~ERROR: 3 is not a valid `bool`.
}

#[kani::proof]
fn check_invalid_local_without_loop() {
    let byte: u8 = 2;
    let _ = read_as_bool(&raw const byte); // ~ERROR: 2 is not a valid `bool`.
}
