const std = @import("std");
const lemma = @import("lemma");

pub fn main(init: std.process.Init) !u8 {
    return lemma.cli.runMain(init);
}
