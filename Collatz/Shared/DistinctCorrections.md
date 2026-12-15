# Charging distinct piece corrections

Shared foundation for [mechanical-arcs](../updates/mechanical-arcs.md)
and [local-repeats](../updates/local-repeats.md). The source is inequality
(1) of [translates-and-defects](../updates/translates-and-defects.md)
(#163). It is a paper proof that relies on a manuscript small-sum estimate,
and that estimate is still an open input.

T is the shortcut map. Logs are binary, λ = log 3 and β = λ − 1. A piece w
of length l and weight a (its number of ones) satisfies

    2^l z = 3^a y + c(w)

between its endpoints y and z
(see [ObservationCorrections](ObservationCorrections.md)).

**Weakened form.** Fix B, C, η > 0 and J. Take L ≤ Cn steps from
x ≤ 2^(Bn), with every state through the endpoint at least 2^(ηn), and split
them into at most J pieces. Then

    L ≤ log x + Σ_{distinct w} log max(1, c(w)) + o(n).           (D)

This follows from #163 (1) by dropping the 3-adic saving and keeping all
factors of each correction. Charging equal corrections of different words
separately only enlarges the right side.

**Correction sizes.**

* c(w) ≤ 3^l − 2^l.
* c(w) ≤ l · 2^(weight w), where a zero has weight 1 and a one has weight λ.
  An odd letter at offset j contributes 2^j · 3^(number of later ones).
* Equivalently, log max(1, c(w)) ≤ l + βa + log(l+1).

With (D), a piece whose length is charged in full contributes only β per
odd step plus O(log n).

**Controls.** For a fixed odd translation u, corrections are multiplied
by u. Absolute values add O_u(1) per piece. So the mirror and +5 satisfy
(D) with the same leading terms on high orbits.
