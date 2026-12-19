import Std

-- S is the prefix-sum path. Cut indices are in [0,n).
def Good (S : Nat → Int) (n j : Nat) : Prop :=
  j < n ∧ (∀ k, k < j → -2 + S k - S j ≥ -1) ∧
    (∀ k, j < k → k < n → S k - S j ≥ -1)

theorem minimumAt (S : Nat → Int) (r : Nat) :
    ∃ i, i ≤ r ∧ ∀ k, k ≤ r → S i ≤ S k := by
  induction r with
  | zero => exact ⟨0, by omega, fun k hk => by simp [show k = 0 by omega]⟩
  | succ r ih =>
    obtain ⟨i, hi, h⟩ := ih
    by_cases c : S i ≤ S (r+1)
    · refine ⟨i, by omega, fun k hk => ?_⟩
      by_cases e : k = r+1
      · exact e.symm ▸ c
      · exact h k (by omega)
    · refine ⟨r+1, by omega, fun k hk => ?_⟩
      by_cases e : k = r+1
      · simp [e]
      · exact Int.le_trans (by omega : S (r+1) ≤ S i) (h k (by omega))

theorem hit (S : Nat → Int) (n : Nat) (z : S 0 = 0)
    (step : ∀ i, i < n → S i - 1 ≤ S (i+1))
    (a : Int) (ha : a ≤ 0) (r : Nat) (hr : r < n) (low : S r ≤ a) :
    ∃ i, i ≤ r ∧ S i = a ∧ ∀ k, k < i → a < S k := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    by_cases h : ∃ k, k < r ∧ S k ≤ a
    · obtain ⟨k,hk,hl⟩ := h
      obtain ⟨i,hi,hh⟩ := ih k hk (by omega) hl
      exact ⟨i,by omega,hh⟩
    · have prev : ∀ k, k < r → a < S k := fun k hk =>
        Int.lt_of_not_ge (fun e => h ⟨k,hk,e⟩)
      refine ⟨r, (by omega), ?_, prev⟩
      cases r with
      | zero => omega
      | succ k => have := prev k (by omega); have := step k (by omega); omega

theorem twoCuts (S : Nat → Int) (n : Nat) (hn : 2 ≤ n)
    (z : S 0 = 0) (last : S n = -2)
    (step : ∀ i, i < n → S i - 1 ≤ S (i+1)) :
    ∃ a b, a ≠ b ∧ ∀ j, Good S n j ↔ j = a ∨ j = b := by
  obtain ⟨r,hr,h⟩ := minimumAt S (n-1)
  have e := step (n-1) (by omega)
  rw [show n-1+1 = n by omega] at e
  have := h (n-1) (by omega)
  obtain ⟨a,ha,ea,pa⟩ := hit S n z step (S r) (by omega) r (by omega) (by omega)
  obtain ⟨b,hb,eb,pb⟩ := hit S n z step (S r+1) (by omega) r (by omega) (by omega)
  refine ⟨a,b,by intro eq; subst b; omega, fun j => ⟨?_,?_⟩⟩
  · rintro ⟨hj,p,q⟩
    by_cases x : j < b
    · have := pb j x
      by_cases lt : j < a
      · have := q a lt (by omega); omega
      · have := pb a (by omega); omega
    by_cases y : b = j
    · omega
    have := p b (by omega)
    by_cases u : j < a
    · have := pa j u; omega
    by_cases v : a < j
    · have := p a v; have := h j (by omega); omega
    omega
  · rintro (rfl|rfl)
    · exact ⟨by omega, fun k hk => by have := pa k hk; omega,
        fun k _ hk => by have := h k (by omega); omega⟩
    · exact ⟨by omega, fun k hk => by have := pb k hk; omega,
        fun k _ hk => by have := h k (by omega); omega⟩

#print axioms twoCuts
