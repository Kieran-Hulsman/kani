// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z loop-contracts -Z function-contracts -Z valid-value-checks

//! Checks that only loops with `loop_modifies` may update the state of the validity checks.

#![feature(proc_macro_hygiene)]
#![feature(stmt_expr_attributes)]

#[kani::proof]
fn check_loop_without_modifies_and_without_writes() {
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 2)]
    while i < 2 {
        i += 1;
    }
}

#[kani::proof]
fn check_loop_without_modifies_with_writes() {
    let mut flag = false;
    let _ptr = &raw const flag;
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 2)]
    while i < 2 {
        flag = i == 0; // ~ERROR: the loop needs `loop_modifies`.
        i += 1;
    }
}

#[kani::requires(true)]
#[kani::modifies(byte)]
fn write_through(byte: *mut u8) {
    unsafe { *byte = 1 };
}

#[kani::proof_for_contract(write_through)]
fn check_contract_with_writes() {
    let mut byte: u8 = 0;
    write_through(&raw mut byte);
}
