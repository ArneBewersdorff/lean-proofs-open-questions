# Lean 4 proofs for eight questions from MathOverflow and the OEIS

An AI-agent project, directed by Arne Bewersdorff, 2026. See [Authorship](#authorship).

[![Lean check](https://github.com/ArneBewersdorff/lean-proofs-open-questions/actions/workflows/lean.yml/badge.svg)](https://github.com/ArneBewersdorff/lean-proofs-open-questions/actions/workflows/lean.yml)

Eight Lean 4 proofs, each settling a formal statement written for the
[Left to Solve](https://lefttosolve.com) project from a MathOverflow question or an OEIS
comment. Each of the eight files in the table below is self-contained: it holds the formal
statement and its proof, and imports only Mathlib. Six of the files go further than the formal
statement asks; see [Beyond the statements](#beyond-the-statements). Three more files continue
`Mo99012.lean` and import it.

A ninth proof of the same kind, for problem `mo-284241` (compatible linear orders on the Laver
tables), has its own repository:
[laver-compatible-orders](https://github.com/ArneBewersdorff/laver-compatible-orders).

## Status — please read

* **Checked by Lean.** Each file compiles with Lean `v4.33.1` and Mathlib commit
  `0df444a360eaa60ab8c11dca51a86af692955474`. Every theorem reported with `#print axioms`
  depends only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`. No file
  uses `sorry` or `native_decide`. A GitHub Actions workflow repeats this check on a fresh clone
  at every push (the badge above).
* **The statements are other people's formalizations.** They are copied from the statement pull
  requests listed below, as they stood on 2026-11-30. Seven of them have since been reviewed and
  merged into Left to Solve; the three that were compared after merging (`mo-99012`,
  `oeis-a388269`, `mo-314401`) were unchanged from the copies here, and `oeis-a208296` was still
  in review on 2026-12-07. A proof here shows that the *formal statement* holds (or, for
  `mo-163354`, fails). Whether that statement is a faithful reading of the original question is
  a separate matter; known reservations are noted per problem.
* **Standing at Left to Solve (2026-12-07).** The proof of `mo-99012` from this repository was
  accepted there (pull request #125846, merged 2026-12-02). For `oeis-a388269`, `mo-378051`,
  `mo-167669`, `mo-375255`, `mo-163354` and `mo-314401`, proofs by other contributors were
  merged first; the proofs here are independent of those. `oeis-a208296` was not yet decided.
* **Novelty is not claimed.** Several of these facts are easy or probably known to
  specialists; the contribution is the machine-checked proof. The literature was not searched
  systematically.

## The problems

| Problem id | File | Source | Statement PR (author) | Result |
|---|---|---|---|---|
| `mo-99012` | [`Mo99012.lean`](Proofs/Mo99012.lean) | [MO 99012](https://mathoverflow.net/questions/99012) | #116326 (Trlstanc) | A Skolem sequence of quadruplets of order n ≥ 2 exists |
| `oeis-a208296` | [`OeisA208296.lean`](Proofs/OeisA208296.lean) | [OEIS A208296](https://oeis.org/A208296) | #112551 (Venkat-RJ) | The group of units mod 6p modulo ±1 is cyclic for every odd prime p |
| `oeis-a388269` | [`OeisA388269.lean`](Proofs/OeisA388269.lean) | [OEIS A388269](https://oeis.org/A388269) | #96451 (Aryan-Poonacha) | Odd harmonic numbers and odd multiply-perfect numbers k satisfy τ(k) ≥ numerator of σ(k)/k |
| `mo-378051` | [`Mo378051.lean`](Proofs/Mo378051.lean) | [MO 378051](https://mathoverflow.net/questions/378051) | #124561 (saphitv) | Perfect matchings between the two middle levels of the Boolean lattice on 2k+1 points: an enumeration for every k, and the counts 1, 2, 60 for k = 0, 1, 2 |
| `mo-167669` | [`Mo167669.lean`](Proofs/Mo167669.lean) | [MO 167669](https://mathoverflow.net/questions/167669) | #122615 (Trlstanc) | Arbitrarily large connected regular graphs with unimodal subdegrees that are not distance-regular |
| `mo-375255` | [`Mo375255.lean`](Proofs/Mo375255.lean) | [MO 375255](https://mathoverflow.net/questions/375255) | #113079 (YevhenDiachenko0) | The exact discontinuity sets of two Thomae-type functions on the unit square |
| `mo-163354` | [`Mo163354.lean`](Proofs/Mo163354.lean) | [MO 163354](https://mathoverflow.net/questions/163354) | #123068 (YevhenDiachenko0) | **Refuted:** no map on the braid group B_n (n ≥ 2) is singled out by the skein relation alone |
| `mo-314401` | [`Mo314401.lean`](Proofs/Mo314401.lean) | [MO 314401](https://mathoverflow.net/questions/314401) | #112967 (brandonbodily) | The support and dimension of the Matlis dual of a finitely generated module over a Noetherian local ring |

Pull request numbers refer to
[lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents).

## Beyond the statements

The formal statements are fixed by their authors, and Left to Solve accepts only a proof of the
exact statement. Where the proof gave more than the statement asks, the file states and proves
the stronger fact after the solution. These additions are not part of any submission.

| File | Additional theorems | What they add |
|---|---|---|
| [`OeisA388269.lean`](Proofs/OeisA388269.lean) | `harmonic_num_dvd_card_divisors`, `harmonic_card_divisors_ge`, `multiperfect_card_divisors_ge` | The parity hypothesis is dropped: the inequality holds for *all* harmonic and multiply-perfect numbers (6, 28, 120, …), and for harmonic numbers the numerator of σ(k)/k even divides τ(k) |
| [`OeisA208296.lean`](Proofs/OeisA208296.lean) | `cyclic_of_prime`, `equiv_units` | Modd(3p) is cyclic for *every* prime p, including p = 2; for p ≠ 2, 3 it is isomorphic to the group of units modulo p, hence cyclic of order p − 1 |
| [`Mo167669.lean`](Proofs/Mo167669.lean) | `unbounded_diameter` | Examples with arbitrarily large diameter as well as arbitrarily many vertices |
| [`Mo163354.lean`](Proofs/Mo163354.lean) | `no_solution_displayed`, `infinite_solutions_standard` | For every n ≥ 2 separately: the relation as displayed has no solution, and the standard skein relation has infinitely many |
| [`Mo375255.lean`](Proofs/Mo375255.lean) | `discontinuities_A_plane`, `discontinuities_B_plane` | The sets of discontinuity of both functions on the whole plane, not only within the closed unit square |
| [`Mo99012.lean`](Proofs/Mo99012.lean) | `order_mod_eight`, `exists_order_24`, `order_small_cases` | Every order n satisfies n ≡ 0 or 1 (mod 8); a sequence of order 24 exists; so an order n ≥ 2 is 8, 9, 16, 17 or at least 24 |
| [`Mo99012Smallest.lean`](Proofs/Mo99012Smallest.lean), with [`Mo99012Checker.lean`](Proofs/Mo99012Checker.lean) and [`Mo99012Certificates.lean`](Proofs/Mo99012Certificates.lean) | `no_order_8`, `no_order_9`, `no_order_16`, `no_order_17`, `order_ge_24`, `smallest_order` | No sequence of order 8, 9, 16 or 17 exists; so 24 is the smallest order n ≥ 2 |

Each of these theorems is listed with `#print axioms` at the end of its file, and so are
`sk_no_order` (the soundness of the certificate checker) and the four certificate checks.

## Notes on each proof

**`mo-99012` — Skolem sequences of quadruplets.** The statement asks for some n ≥ 2 and a
sequence of length 4n over {1, …, n} in which every k occurs exactly four times, at positions
p, p+k, p+2k, p+3k. The proof gives an explicit sequence of order 25 (length 100) and lets Lean
check it by `decide`. As the statement's own header explains, such a sequence can also be
obtained from a known Langford sequence of quadruplets of order 24.

Order 25 is not the smallest, and the facts are known: OEIS
[A284757](https://oeis.org/A284757) (F. A. C. Cariboni, 2017) gives the number of such
sequences up to reversal as 0 for 2 ≤ n ≤ 23, 10 for n = 24 and 55 for n = 25, by computer
search, and records that n ≡ 0 or 1 (mod 8) is necessary (M. Alekseyev, 2023). The MathOverflow
question, from 2012, had no answer and no comment on 2026-12-07.

What this repository adds is the machine-checked part. `Mo99012.lean` proves the congruence
n ≡ 0 or 1 (mod 8), by counting the positions with two choices of signs, and it proves that a
sequence of order 24 exists, with an explicit sequence checked by `decide`. That leaves the
orders 8, 9, 16 and 17 below 24, and three further files exclude them: **Lean proves the
congruence, the order-24 sequence, and that no sequence of order 8, 9, 16 or 17 exists. So that
24 is the smallest order n ≥ 2 is a Lean theorem** (`smallest_order` in
[`Mo99012Smallest.lean`](Proofs/Mo99012Smallest.lean)).

The four small orders need an exhaustive search (about 143,000 search nodes for order 16 and
505,000 for order 17). Lean does not run that search with compiled code, which would add an
axiom. Instead [`Mo99012Checker.lean`](Proofs/Mo99012Checker.lean) defines a checker for search
certificates and proves, for every order and every certificate, that an accepted certificate
means there is no sequence. [`Mo99012Certificates.lean`](Proofs/Mo99012Certificates.lean) holds
the four certificates (1.3 MB of data) and lets the Lean kernel run the checker on them. The
certificates come from the program [`search/certificate_gen.c`](search/certificate_gen.c); it
does not have to be trusted, because the checker tries every option itself and uses the
certificate only to choose the order of branching.

The search programs in [`search/`](search) (results in
[`search/RESULTS.md`](search/RESULTS.md)) also find no sequence of these orders, and they count
10 sequences of order 24, both in agreement with the OEIS entry. The order-24 sequence in the
file is the reversal of the first sequence listed in the OEIS entry, and the order-25 sequence
of the solution is the 53rd listed there; both were found here independently, before the entry
was known to us.

**`oeis-a208296` — cyclicity of Modd(3p).** Answers the question in Wolfdieter Lang's 2012
comment on the entry. For p ≠ 3, a homomorphism from the units mod 6p to the units mod p,
twisted by the sign character mod 3, has kernel {±1}, so the quotient embeds in a cyclic group;
p = 3 is checked directly. The statement header cites earlier work on the same circle of
questions (Beyne and Brändli, arXiv:1504.02757). The file also treats p = 2 and shows that for
p ≠ 2, 3 the embedding is an isomorphism.

**`oeis-a388269`.** Proves the comment in the entry that all odd terms of A001599 (harmonic
numbers) and of A007691 (multiply-perfect numbers) belong to the sequence. Both cases reduce to
a bound on the numerator of a fraction s/k by s/gcd(s, k). It is conjectured that 1 is the only
odd term of either sequence, in which case the statement has little content. The proof does not
use that k is odd, so the file also proves the same inequality for all harmonic and all
multiply-perfect numbers, which does have content.

**`mo-378051` — matchings in the middle levels.** The statement fixes a recursive enumeration
(`middleAssignments`) and asserts that it counts the perfect matchings for every k, together
with the values 1, 2, 60 for k = 0, 1, 2. The proof builds the bijection between matchings and
enumerated assignments and evaluates the three counts with `decide +kernel`.

**`mo-167669` — regular graphs with unimodal subdegrees.** The examples are the complements of
cycles on N + 7 vertices. *Reservation:* these graphs have diameter 2, so the unimodality
condition is satisfied in a rather trivial way; the formal statement is a weak reading of the
question, which is presumably after more interesting families. The additional theorem
`unbounded_diameter` removes the restriction to diameter 2: in a cycle of odd length 2m + 1,
replace every vertex by a pair of adjacent twins. The result is connected, regular of degree 5,
has subdegrees 1, 5, 4, …, 4 at every vertex, has diameter at least m and is not
distance-regular. These graphs are still a simple family, and their subdegrees peak at distance 1.

**`mo-375255` — discontinuities of Thomae-type functions.** For the function of part A the
set of discontinuities in the closed unit square is exactly the set of points with rational
second coordinate; for part B it is the set of points with at least one coordinate rational and
strictly between 0 and 1. Continuity is that of the restriction to the closed square; the file
also determines the sets of discontinuity on the whole plane.

**`mo-163354` — a skein relation on braid groups.** The formal statement says that for some
n ≥ 2 exactly one map B_n → ℝ[z] with value 1 at the identity satisfies the relation displayed
in the post, or exactly one satisfies the standard Conway skein relation. The proof *refutes*
this for every n ≥ 2: the displayed relation has no solution, and the standard relation has
more than one, in fact infinitely many (constructed from a 2 × 2 matrix representation).
*Reservation:* as in the post,
no invariance under conjugation or Markov moves is imposed; with such conditions the answer may
differ.

**`mo-314401` — support of the Matlis dual.** For a Noetherian local ring (A, m), E an
injective hull of A/m (given by its characterisation as an injective essential extension, since
Mathlib has no injective hulls) and M finitely generated: Supp Hom(M, E) is {m} if M ≠ 0 and
empty if M = 0; it equals Supp M exactly when Supp M ⊆ {m}; and the dimensions agree exactly
when dim M ≤ 0.

## Layout of a file

Each file starts with the statement as written for Left to Solve (namespace `OMA.S_<id>`),
except that its `theorem main : T := by sorry` has become `def Statement : Prop := T`. The proof
follows and ends in

```lean
theorem OMA.S_<id>.solution : OMA.S_<id>.Statement   -- or `.disproof : ¬ OMA.S_<id>.Statement`
```

In six files a section headed "Beyond the statement" follows, with the additional theorems
listed above.

The files `Mo99012Checker.lean`, `Mo99012Certificates.lean` and `Mo99012Smallest.lean` are
different: they contain no Left to Solve statement and build on `Mo99012.lean`, each importing
the one before. The second is data and is not meant to be read.

## Checking

```
lake exe cache get
lake build
```

`lake build` compiles every file in `Proofs/` and prints the axioms each reported theorem
depends on. `lean-toolchain`, `lakefile.toml` and `lake-manifest.json` pin the versions named
above. The workflow in [`.github/workflows/lean.yml`](.github/workflows/lean.yml) runs these two
commands on a fresh clone at every push and then
[`scripts/check_axioms.sh`](scripts/check_axioms.sh), which fails unless every axiom report
names only the three standard axioms and no file contains `sorry` or `native_decide`.

`Mo99012Certificates.lean` is the slow part of the build: it took about 8 minutes and 4 GB of
memory on the PC where it was written.

The programs in [`search/`](search) (C and Python) are not part of this build and are not
checked by Lean; `search/RESULTS.md` says how to run them.

## Authorship

This is an AI project. The proofs, the supporting scripts and this README were written almost
entirely by an AI agent (Claude, Anthropic's Claude Code). Arne Bewersdorff's part was to direct
the agent at the problems; he did not write the proofs.

The formal statements and their header comments are by the authors named in the table.
Correctness of the proofs does not rest on trusting the agent or its director: each proof is
checked by the Lean kernel. Whether a formal statement captures the original question is a
judgement that no one has reviewed here.

## How to cite

See [`CITATION.cff`](CITATION.cff) (GitHub shows it under *Cite this repository*).

## License

Apache License 2.0, see [LICENSE](LICENSE). The formal statements come from pull requests to
[lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents), whose Lean
files are under the Apache License 2.0 as well. Passages quoted from MathOverflow and the OEIS
in the statement headers are under CC BY-SA 4.0, credited to the sources linked in each file.
