import Init
set_option autoImplicit false
namespace Varying

-- A i represents the original term at i+2. The increment u i
-- is used to form A (i+r). Only the first r+1 terms of A are seeds.
def D (A : Nat → Nat) (r i : Nat) := A (i+r) - A i
structure System (A u : Nat → Nat) (r C : Nat) : Prop where
  lag : 0 < r
  pos : ∀ i, 0 < A i
  bound : ∀ i, u i ≤ C
  seed : A 0 ≤ A r
  recu : ∀ i, A (i+1+r) = A (i+1) + (u (i+1) + A (i+r) % A i)

variable {A u : Nat → Nat} {r C : Nat}
variable (h : System A u r C)


theorem grow (i : Nat) : A (i+r) = A i + D A r i := by
  unfold D
  cases i with
  | zero =>
    have e : A 0 ≤ A (0+r) := by simpa using h.seed
    omega
  | succ j =>
    have e := h.recu j
    omega

theorem step (i : Nat) : D A r (i+1) = u (i+1) + D A r i % A i := by
  have t := h.recu i
  rw [grow h i, Nat.add_mod_left] at t
  have v := grow h (i+1)
  omega

theorem drift (i k : Nat) : D A r (i+k) ≤ D A r i + k*C := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, step h, Nat.succ_mul]
    have b := h.bound (i+k+1)
    have m := Nat.mod_le (D A r (i+k)) (A (i+k))
    omega

theorem barrier (i : Nat) (bad : A (i+r) ≤ D A r (i+r)) : A i ≤ r*C := by
  have g := grow h i
  have e := drift h i r
  omega

def atR (s r k : Nat) := s + k*r

theorem along (s k : Nat) :
    A (atR s r (k+1)) = A (atR s r k) + D A r (atR s r k) := by
  unfold atR
  rw [Nat.succ_mul, ← Nat.add_assoc, grow h]

theorem mono (s j k : Nat) (jk : j ≤ k) :
    A (atR s r j) ≤ A (atR s r k) := by
  induction k with
  | zero =>
    have t : j = 0 := by omega
    rw [t] <;> exact Nat.le_refl _
  | succ k ih =>
    by_cases t : j = k+1
    · rw [t] <;> exact Nat.le_refl _
    · have e := ih (by omega)
      rw [along h]
      omega

def Bad (A : Nat → Nat) (r i : Nat) := A i ≤ D A r i

theorem countBound (s : Nat) (f : Nat → Nat) (k : Nat)
    (inc : ∀ j, j ≤ k → f j < f (j+1))
    (bad : ∀ j, j ≤ k+1 → Bad A r (atR s r (f j))) :
    2^k ≤ r*C := by
  have low : ∀ j, j ≤ k → 2^j ≤ A (atR s r (f j)) := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [Nat.pow_zero]
      exact h.pos _
    | succ j ih =>
      intro e
      have t := ih (by omega)
      have b : A (atR s r (f j)) ≤ D A r (atR s r (f j)) := bad j (by omega)
      have v := mono h s (f j+1) (f (j+1)) (inc j (by omega))
      rw [along h] at v
      rw [Nat.pow_succ]
      omega
  have last := inc k (by omega)
  have e : f (k+1) = f (k+1)-1+1 := by omega
  have b := bad (k+1) (by omega)
  unfold Bad at b
  rw [e] at b
  have idx : atR s r (f (k+1)-1+1) = atR s r (f (k+1)-1) + r := by
    unfold atR
    rw [Nat.succ_mul, Nat.add_assoc]
  rw [idx] at b
  exact Nat.le_trans (low k (by omega))
    (Nat.le_trans (mono h s (f k) (f (k+1)-1) (by omega)) (barrier h _ b))

theorem eventualLane (s : Nat) :
    ∃ K, ∀ k, K ≤ k → D A r (atR s r k) < A (atR s r k) := by
  by_cases e : ∃ j, r*C < A (atR s r j)
  · obtain ⟨j,hj⟩ := e
    refine ⟨j+1, ?_⟩
    intro k hk
    cases k with
    | zero => omega
    | succ k =>
      have m := mono h s j k (by omega)
      have idx : atR s r (k+1) = atR s r k + r := by
        unfold atR
        rw [Nat.succ_mul, Nat.add_assoc]
      rw [idx]
      exact Nat.lt_of_not_ge (fun bad => by
        have b := barrier h (atR s r k) bad
        omega)
  · have aux : ∀ b : Nat, (∀ j, A (atR s r j) ≤ b) →
        ∃ K, ∀ k, K ≤ k → D A r (atR s r k) < A (atR s r k) := by
      intro b
      induction b with
      | zero =>
        intro hb
        have z := hb 0
        have p := h.pos (atR s r 0)
        omega
      | succ b ih =>
        intro hb
        by_cases hit : ∃ j, A (atR s r j) = b+1
        · obtain ⟨j,hj⟩ := hit
          refine ⟨j, ?_⟩
          intro k hk
          have m := mono h s j k hk
          have z := hb (k+1)
          rw [along h] at z
          omega
        · apply ih
          intro j
          have t : A (atR s r j) ≠ b+1 := fun v => hit ⟨j,v⟩
          have z := hb j
          omega
    exact aux (r*C) (fun j => Nat.le_of_not_gt (fun b => e ⟨j,b⟩))

theorem eventual :
    ∃ N, ∀ i, N ≤ i → A (i+1+r) + A i = A (i+1) + u (i+1) + A (i+r) := by
  have common : ∀ t : Nat, ∃ K, ∀ s, s < t → ∀ k, K ≤ k →
      D A r (atR s r k) < A (atR s r k) := by
    intro t
    induction t with
    | zero => exact ⟨0,fun _ e => by omega⟩
    | succ t ih =>
      obtain ⟨K,b⟩ := ih
      obtain ⟨J,c⟩ := eventualLane h t
      refine ⟨K+J, ?_⟩
      intro s hs k hk
      by_cases u0 : s = t
      · rw [u0]
        exact c k (by omega)
      · exact b s (by omega) k (by omega)
  obtain ⟨K,hK⟩ := common r
  refine ⟨K*r, ?_⟩
  intro i hi
  have q : K ≤ i/r := (Nat.le_div_iff_mul_le h.lag).mpr hi
  have l := hK (i%r) (Nat.mod_lt i h.lag) (i/r) q
  have idx : atR (i%r) r (i/r) = i := by
    unfold atR
    rw [Nat.mul_comm, Nat.mod_add_div]
  rw [idx] at l
  have v := step h i
  rw [Nat.mod_eq_of_lt l] at v
  have x := grow h (i+1)
  have y := grow h i
  omega

#print axioms eventual
#print axioms countBound
end Varying
