//! Safe transport for cppl-vir. Link with libcpplvir and decode the JSON-RPC
//! reply in your frontend. Transport success does not imply a proven claim.
use std::ffi::{c_char, c_void, CStr};
use std::ptr::NonNull;

#[link(name = "cpplvir")]
extern "C" {
    fn cppl_vir_abi_version() -> u32;
    fn cppl_vir_create() -> *mut c_void;
    fn cppl_vir_destroy(session: *mut c_void);
    fn cppl_vir_request(session: *mut c_void, data: *const c_char, size: usize) -> *const c_char;
}

#[derive(Debug)]
pub enum Error {
    Abi,
    Allocation,
    Transport,
    Encoding,
}

pub struct Session(NonNull<c_void>);

impl Session {
    pub fn new() -> Result<Self, Error> {
        // SAFETY: ABI discovery has no preconditions. The factory gives
        // this object exclusive ownership until Drop.
        unsafe {
            if cppl_vir_abi_version() != 1 {
                return Err(Error::Abi);
            }
            NonNull::new(cppl_vir_create())
                .map(Self)
                .ok_or(Error::Allocation)
        }
    }

    pub fn request(&mut self, message: &str) -> Result<&str, Error> {
        // SAFETY: The input remains live for the call. The reply is a
        // session-owned C string. The borrow prevents a second call or
        // destruction while Rust is reading it.
        unsafe {
            let ptr = cppl_vir_request(self.0.as_ptr(), message.as_ptr().cast(), message.len());
            if ptr.is_null() {
                return Err(Error::Transport);
            }
            CStr::from_ptr(ptr).to_str().map_err(|_| Error::Encoding)
        }
    }
}

impl Drop for Session {
    fn drop(&mut self) {
        // SAFETY: The handle is unique and no reply can outlive it.
        unsafe { cppl_vir_destroy(self.0.as_ptr()) }
    }
}
