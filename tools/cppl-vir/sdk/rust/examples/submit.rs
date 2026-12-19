use cppl_vir::Session;
use std::io::{self, BufRead};

fn main() {
    let mut session = Session::new().expect("VIR ABI version 1");
    for line in io::stdin().lock().lines() {
        let request = line.expect("UTF-8 request");
        println!("{}", session.request(&request).expect("transport"));
    }
}
