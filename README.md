# cute

A proof assistant for cubical type theory, written in heff. Verified programs come out as heff or C.

```sh
heff build                             # needs heff 0.8.3
.heff/bin/cute check examples/Fill.ct  # check proofs
.heff/bin/cute emit examples/Info.ct   # write heff and C
heff test
```

A program is proved against its contract ([`examples/Fill.ct`](examples/Fill.ct)), and the contract goes with it into the C:

```c
/*@
    requires \valid(cells + (0 .. cells__length - 1)) && cells__length <= 9223372036854775807;
    requires count == cells__length;
    assigns cells[0 .. cells__length - 1];
    ensures \result == cells__length;
    ensures (\forall integer k__0; 0 <= k__0 < cells__length ==> (cells[k__0] == what));
*/
uint64_t fill(int64_t what, uint64_t count, int64_t *cells, uint64_t cells__length);
```

Proved in [`lib/Cute`](lib/Cute): univalence, π₁(S¹) ≃ ℤ, π₂(S²) ≃ ℤ, the Brunerie number, the Hopf fibration with total space S³, and [more](lib/Cute/Theorem).

The language, and what is trusted: [`docs/design.md`](docs/design.md).
