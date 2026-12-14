# A modular recurrence with bounded, varying increments

[Read the note (PDF)](Varying.pdf) · [Lean 4 proof](Varying.lean) · [Earlier note on constant increments](https://github.com/milarapa2/a330715-stabilization) · [OEIS A330715](https://oeis.org/A330715) · Archived on Zenodo: [doi:10.5281/zenodo.25191676](https://doi.org/10.5281/zenodo.25191676)

**The remainder eventually reduces to one subtraction, even when the increments change at every step.** There is a uniform bound on the number of exceptions. The last exception can nevertheless occur arbitrarily late.

## Statement

Fix integers $r\ge 1$ and $C\ge 0$. Start with any $r+1$ positive integers $a_1,\ldots,a_{r+1}$. At each step $n\ge r+2$, choose an integer $0\le c_n\le C$ and set

$$
a_n=a_{n-r}+c_n+(a_{n-1}\bmod a_{n-r-1}).
$$

For all sufficiently large $n$ we have

$$
a_n=a_{n-r}+c_n+a_{n-1}-a_{n-r-1}.
$$

Call a step exceptional if this equality fails. Starting at $n=r+3$, the total number of exceptions is at most

- $r$ if $C=0$,
- $r(2+\lfloor\log_2(rC)\rfloor)$ if $C\ge 1$.

For example, with $r=2$ and increments from 0 to 10, there are at most 12 exceptional steps from index 5 onward. The bound excludes the first update at index 4. We make no claim of optimality. Determining future terms still requires knowing the future increments.

## Proof

Use zero-based indices $i\ge 0$ and put

$$
A_i=a_{i+2},\qquad u_i=c_{i+r+2},\qquad D_i=A_{i+r}-A_i.
$$

The first update gives $A_r\ge A_0$. All differences $D_i$ are nonnegative. Subtracting $A_i$ once inside the remainder gives

$$
D_{i+1}=u_{i+1}+(D_i\bmod A_i)\le D_i+C.
$$

Step $n=i+r+3$ is exceptional precisely when $D_i\ge A_i$. Two observations control these indices.

1. **Doubling.** Within each residue class modulo $r$, the values of $A$ never decrease. At an exceptional index $i$ we have $A_{i+r}=A_i+D_i\ge 2A_i$.
2. **Barrier.** If $i+r$ is exceptional, then $A_i+D_i=A_{i+r}\le D_{i+r}\le D_i+rC$. Hence $A_i\le rC$.

Suppose one residue class contains $k+2$ exceptional indices in increasing order. By the penultimate one, the value of $A$ has doubled at least $k$ times from an initial value of at least one. The predecessor of the last exceptional index in that residue class lies at or after the penultimate exception. Its value is therefore at least $2^k$ and, by the barrier, at most $rC$. This proves $2^k\le rC$. Summing the resulting bounds over the $r$ residue classes proves the claim.

## Why the hypotheses matter

**An arbitrarily late exception.** Start with all ones. Choose every increment to be zero except for a single 1 at an arbitrarily late step $t$. Then $a_t=2$. At step $t+1$, the remainder of 2 modulo 1 is 0, whereas subtracting 1 once gives 1.

**Unbounded increments.** Start with $a_j=2^j$ for the first $r+1$ terms. Choose $c_n=2^n-2^{n-r}$ thereafter. Each remainder vanishes, so $a_n=2^n$ continues by induction. A single subtraction gives a positive result at every step.

## Reproducing the formal verification

With Lean 4.10.0, run the following command in this directory.

```sh
lean -j1 Varying.lean
```

The file imports only Init. Its two principal theorems are:

- [Varying.eventual](Varying.lean#L145) proves the eventual identity.
- [Varying.countBound](Varying.lean#L71) proves the per-class implication from $k+2$ exceptions to $2^k\le rC$.

The formalization starts with the shifted sequence $A$ and allows any positive seeds with $A_0\le A_r$. The translation from the original indexing, the summed logarithmic bound and the examples above are elementary deductions given in this note. Both Lean theorems were checked with dependencies propext, Classical.choice and Quot.sound.

## Context

The original OEIS sequence uses lag two, three initial ones and a constant increment of one. [Left to Solve](https://lefttosolve.com/p/oeis-a330715) records a formal solution for those fixed parameters. This follow-up studies arbitrary lags and bounded nonnegative inputs, including zeros. The earlier constant-increment result gives sharper time thresholds under its stronger hypotheses.

This AI-assisted research note has not undergone journal peer review. No priority claim is made. References to earlier treatments are welcome.

## How to cite

Vít Pechlát, *A modular recurrence with bounded, varying increments*, Zenodo, 2026. https://doi.org/10.5281/zenodo.25191676
