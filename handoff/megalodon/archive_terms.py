"""Decode the exact, alpha-invariant Miz3 sequent into hol2mg's typed IR."""

from measure_overlap import Sequent, serialize_core


class TypedSequent(Sequent):
    def ty(self):
        tag = self.next_byte()
        name = self.atom().decode()
        if tag == b"v":
            return ["v", name]
        if tag != b"t" or self.next_byte() != b"[":
            raise ValueError("bad HOL type")
        args = []
        while self.data[self.i:self.i+1] != b"]":
            args.append(self.ty())
        self.i += 1
        return ["c", name, args]

    def term(self, depth=0):
        tag = self.next_byte()
        if tag == b"b":
            level = int(self.atom())
            if not 0 <= level < depth:
                raise ValueError("out-of-scope bound variable")
            return ["B", depth - level - 1]
        if tag in (b"f", b"c"):
            return ["V" if tag == b"f" else "K", self.atom().decode(), self.ty()]
        if tag == b"l":
            ty = self.ty()
            stem = "n" if ty[1] == "num" else "x"
            if ty[1] == "fun":
                stem = "P" if ty[2][1][1] == "bool" else "f"
            return ["L", stem, ty, self.term(depth + 1)]
        if tag == b"a":
            return ["A", self.term(depth), self.term(depth)]
        raise ValueError("bad HOL term")

    def decode(self):
        concl = self.term()
        hyps = []
        while self.i < len(self.data):
            if self.next_byte() != b"\n":
                raise ValueError("bad hypothesis separator")
            hyps.append(self.term())
        result = {"concl": concl, "hyps": hyps}
        if serialize_core(result) != self.data:
            raise ValueError("decoded HOL terms do not round-trip to the edition sequent")
        return result
