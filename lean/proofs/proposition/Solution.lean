import Target


noncomputable def admittingBoards (n : ℕ) : Finset (Finset (LewisWon43Cell n)) := by
  classical
  exact (Finset.univ : Finset (LewisWon43Cell n)).powerset.filter
    (fun W => ∃ R, LewisWon43IsComplete W R)

theorem mem_admittingBoards {n : ℕ} {W : Finset (LewisWon43Cell n)} :
    W ∈ admittingBoards n ↔ ∃ R, LewisWon43IsComplete W R := by
  classical
  simp [admittingBoards, Finset.mem_powerset]

theorem card_admittingBoards (n : ℕ) :
    (admittingBoards n).card = LewisWon43AdmittingCount n := rfl

theorem admittingCount_le_all (n : ℕ) :
    LewisWon43AdmittingCount n ≤ 2 ^ (n * n) := by
  classical
  rw [← card_admittingBoards]
  calc
    (admittingBoards n).card ≤
        ((Finset.univ : Finset (LewisWon43Cell n)).powerset).card :=
      Finset.card_le_card (by
        intro W hW
        exact Finset.mem_powerset.mpr (Finset.subset_univ W))
    _ = 2 ^ (n * n) := by
      simp [Finset.card_powerset, Fintype.card_prod]

private theorem between_of_le {α : Type*} [LinearOrder α] {a b t : α}
    (ha : a ≤ t) (hb : t ≤ b) : min a b ≤ t ∧ t ≤ max a b :=
  ⟨(min_le_left a b).trans ha, hb.trans (le_max_right a b)⟩

private theorem between_of_ge {α : Type*} [LinearOrder α] {a b t : α}
    (hb : b ≤ t) (ha : t ≤ a) : min a b ≤ t ∧ t ≤ max a b :=
  ⟨(min_le_right a b).trans hb, ha.trans (le_max_left a b)⟩

private theorem down_eq_of_black_neighbors {n : ℕ}
    {W : Finset (LewisWon43Cell n)} {u i v j : Fin n}
    (hu : u.val + 1 = i.val) (hv : i.val + 1 = v.val)
    (hup : (u, j) ∉ W) (hdown : (v, j) ∉ W)
    {d : LewisWon43Cell n} (h : LewisWon43SameDown W (i, j) d) :
    d = (i, j) := by
  rcases lt_trichotomy d.1 i with hlt | heq | hgt
  · change d.1.val < i.val at hlt
    have hmid : min i d.1 ≤ u ∧ u ≤ max i d.1 :=
      between_of_ge (show d.1 ≤ u by change d.1.val ≤ u.val; omega)
        (show u ≤ i by change u.val ≤ i.val; omega)
    exact (hup (h.2 u hmid.1 hmid.2)).elim
  · exact Prod.ext heq h.1.symm
  · change i.val < d.1.val at hgt
    have hmid : min i d.1 ≤ v ∧ v ≤ max i d.1 :=
      between_of_le (show i ≤ v by change i.val ≤ v.val; omega)
        (show v ≤ d.1 by change v.val ≤ d.1.val; omega)
    exact (hdown (h.2 v hmid.1 hmid.2)).elim

/-- Two adjacent whites whose vertical neighbors are black force two rooks into one run. -/
theorem isolated_pair_obstruction {n : ℕ}
    {W R : Finset (LewisWon43Cell n)} {u i v j l : Fin n}
    (hu : u.val + 1 = i.val) (hv : i.val + 1 = v.val)
    (hl : j.val + 1 = l.val)
    (hj : (i, j) ∈ W) (hw : (i, l) ∈ W)
    (huj : (u, j) ∉ W) (hvj : (v, j) ∉ W)
    (hul : (u, l) ∉ W) (hvl : (v, l) ∉ W) :
    ¬ LewisWon43IsComplete W R := by
  intro hc
  obtain ⟨dj, ⟨hdj, hrunj⟩, _⟩ := (hc.2 (i, j) hj).2
  obtain ⟨dl, ⟨hdl, hrunl⟩, _⟩ := (hc.2 (i, l) hw).2
  have hrj : (i, j) ∈ R := down_eq_of_black_neighbors hu hv huj hvj hrunj ▸ hdj
  have hrl : (i, l) ∈ R := down_eq_of_black_neighbors hu hv hul hvl hrunl ▸ hdl
  have hself : LewisWon43SameAcross W (i, j) (i, j) := by
    refine ⟨rfl, ?_⟩
    intro t h₁ h₂
    have he : t = j := le_antisymm (by simpa using h₂) (by simpa using h₁)
    simpa [he] using hj
  have hpair : LewisWon43SameAcross W (i, j) (i, l) := by
    have hjl : j ≤ l := by change j.val ≤ l.val; omega
    refine ⟨rfl, ?_⟩
    intro t h₁ h₂
    rw [min_eq_left hjl] at h₁
    rw [max_eq_right hjl] at h₂
    change j.val ≤ t.val at h₁
    change t.val ≤ l.val at h₂
    by_cases he : t.val = j.val
    · have ht : t = j := Fin.ext he
      simpa [ht] using hj
    · have ht : t = l := Fin.ext (by omega)
      simpa [ht] using hw
  obtain ⟨d, _, huniq⟩ := (hc.2 (i, j) hj).1
  have he : (i, j) = (i, l) :=
    (huniq (i, j) ⟨hrj, hself⟩).trans (huniq (i, l) ⟨hrl, hpair⟩).symm
  have he' : j.val = l.val := congrArg (fun c : LewisWon43Cell n => c.2.val) he
  omega

def cellParity {n : ℕ} (c : LewisWon43Cell n) : ℕ :=
  (c.1.val + c.2.val) % 2

private theorem across_eq_of_constant_parity {n : ℕ}
    {W : Finset (LewisWon43Cell n)} {p : ℕ}
    (hW : ∀ c ∈ W, cellParity c = p) {c d : LewisWon43Cell n}
    (hc : c ∈ W) (h : LewisWon43SameAcross W c d) : d = c := by
  by_contra hne
  have hcol : d.2 ≠ c.2 := fun he => hne (Prod.ext h.1.symm he)
  rcases lt_or_gt_of_ne hcol with hlt | hgt
  · change d.2.val < c.2.val at hlt
    let j : Fin n := ⟨c.2.val - 1, by have := c.2.isLt; omega⟩
    have hb : min c.2 d.2 ≤ j ∧ j ≤ max c.2 d.2 :=
      between_of_ge (show d.2 ≤ j by change d.2.val ≤ c.2.val - 1; omega)
        (show j ≤ c.2 by change c.2.val - 1 ≤ c.2.val; omega)
    have hp := hW (c.1, j) (h.2 j hb.1 hb.2)
    have hpc := hW c hc
    change (c.1.val + (c.2.val - 1)) % 2 = p at hp
    change (c.1.val + c.2.val) % 2 = p at hpc
    omega
  · change c.2.val < d.2.val at hgt
    let j : Fin n := ⟨c.2.val + 1, by have := d.2.isLt; omega⟩
    have hb : min c.2 d.2 ≤ j ∧ j ≤ max c.2 d.2 :=
      between_of_le (show c.2 ≤ j by change c.2.val ≤ c.2.val + 1; omega)
        (show j ≤ d.2 by change c.2.val + 1 ≤ d.2.val; omega)
    have hp := hW (c.1, j) (h.2 j hb.1 hb.2)
    have hpc := hW c hc
    change (c.1.val + (c.2.val + 1)) % 2 = p at hp
    change (c.1.val + c.2.val) % 2 = p at hpc
    omega

private theorem down_eq_of_constant_parity {n : ℕ}
    {W : Finset (LewisWon43Cell n)} {p : ℕ}
    (hW : ∀ c ∈ W, cellParity c = p) {c d : LewisWon43Cell n}
    (hc : c ∈ W) (h : LewisWon43SameDown W c d) : d = c := by
  by_contra hne
  have hrow : d.1 ≠ c.1 := fun he => hne (Prod.ext he h.1.symm)
  rcases lt_or_gt_of_ne hrow with hlt | hgt
  · change d.1.val < c.1.val at hlt
    let i : Fin n := ⟨c.1.val - 1, by have := c.1.isLt; omega⟩
    have hb : min c.1 d.1 ≤ i ∧ i ≤ max c.1 d.1 :=
      between_of_ge (show d.1 ≤ i by change d.1.val ≤ c.1.val - 1; omega)
        (show i ≤ c.1 by change c.1.val - 1 ≤ c.1.val; omega)
    have hp := hW (i, c.2) (h.2 i hb.1 hb.2)
    have hpc := hW c hc
    change ((c.1.val - 1) + c.2.val) % 2 = p at hp
    change (c.1.val + c.2.val) % 2 = p at hpc
    omega
  · change c.1.val < d.1.val at hgt
    let i : Fin n := ⟨c.1.val + 1, by have := d.1.isLt; omega⟩
    have hb : min c.1 d.1 ≤ i ∧ i ≤ max c.1 d.1 :=
      between_of_le (show c.1 ≤ i by change c.1.val ≤ c.1.val + 1; omega)
        (show i ≤ d.1 by change c.1.val + 1 ≤ d.1.val; omega)
    have hp := hW (i, c.2) (h.2 i hb.1 hb.2)
    have hpc := hW c hc
    change ((c.1.val + 1) + c.2.val) % 2 = p at hp
    change (c.1.val + c.2.val) % 2 = p at hpc
    omega

theorem complete_of_constant_parity {n : ℕ} {W : Finset (LewisWon43Cell n)}
    {p : ℕ} (hW : ∀ c ∈ W, cellParity c = p) : LewisWon43IsComplete W W := by
  refine ⟨fun _ h => h, ?_⟩
  intro c hc
  constructor
  · refine ⟨c, ⟨hc, rfl, ?_⟩, fun d hd => across_eq_of_constant_parity hW hc hd.2⟩
    intro j h₁ h₂
    have he : j = c.2 := le_antisymm (by simpa using h₂) (by simpa using h₁)
    simpa [he] using hc
  · refine ⟨c, ⟨hc, rfl, ?_⟩, fun d hd => down_eq_of_constant_parity hW hc hd.2⟩
    intro i h₁ h₂
    have he : i = c.1 := le_antisymm (by simpa using h₂) (by simpa using h₁)
    simpa [he] using hc

/-- Every subset of the larger checkerboard class admits the placement with a rook on each white. -/
theorem checkerboard_count (n : ℕ) :
    2 ^ ((n * n + 1) / 2) ≤ LewisWon43AdmittingCount n := by
  classical
  let U : Finset (LewisWon43Cell n) := Finset.univ
  have hU : U.card = n * n := by simp [U, Fintype.card_prod]
  have hhalf : ∃ p : ℕ, (n * n + 1) / 2 ≤ (U.filter fun c => cellParity c = p).card := by
    have hsum := Finset.card_filter_add_card_filter_not (s := U) (fun c => cellParity c = 0)
    have hclasses : (U.filter fun c => ¬ cellParity c = 0) =
        (U.filter fun c => cellParity c = 1) := by
      ext c
      simp only [Finset.mem_filter]
      have hlt : cellParity c < 2 := by unfold cellParity; omega
      constructor
      · rintro ⟨hc, hp⟩
        exact ⟨hc, by omega⟩
      · rintro ⟨hc, hp⟩
        exact ⟨hc, by omega⟩
    rw [hclasses, hU] at hsum
    by_cases hz : (n * n + 1) / 2 ≤ (U.filter fun c => cellParity c = 0).card
    · exact ⟨0, hz⟩
    · exact ⟨1, by omega⟩
  obtain ⟨p, hp⟩ := hhalf
  let S : Finset (LewisWon43Cell n) := U.filter fun c => cellParity c = p
  have hsub : S.powerset ⊆ admittingBoards n := by
    intro W hW
    refine mem_admittingBoards.mpr ⟨W, complete_of_constant_parity (p := p) ?_⟩
    intro c hc
    have hcS : c ∈ U.filter (fun d : LewisWon43Cell n => cellParity d = p) :=
      Finset.mem_powerset.mp hW hc
    exact (Finset.mem_filter.mp hcS).2
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_powerset, card_admittingBoards] at hcard
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) hp).trans hcard

theorem admittingCount_pos (n : ℕ) : 0 < LewisWon43AdmittingCount n :=
  (pow_pos (by decide : 0 < (2 : ℕ)) _).trans_le (checkerboard_count n)

private def cellBit {C : Type*} [DecidableEq C] (W : Finset C) (c : C) : Bool :=
  decide (c ∈ W)

/-- Reading every patch and every cell outside the patches determines the board. -/
private theorem card_avoiding_bits {C T P : Type*} [Fintype C] [Fintype T] [Fintype P]
    [DecidableEq C] (e : T × P ↪ C) (bad : P → Bool) (boards : Finset (Finset C))
    (hAvoid : ∀ W ∈ boards, ∀ t, (fun p => cellBit W (e (t, p))) ≠ bad) :
    boards.card ≤ (2 ^ Fintype.card P - 1) ^ Fintype.card T *
        2 ^ (Fintype.card C - Fintype.card T * Fintype.card P) := by
  classical
  let Allowed := { p : P → Bool // p ≠ bad }
  let Outside := { c : C // c ∉ Set.range e }
  let encode : ↥boards → (T → Allowed) × (Outside → Bool) :=
    fun W => (fun t => ⟨fun p => cellBit W.val (e (t, p)), hAvoid W.val W.property t⟩,
      fun c => cellBit W.val c.val)
  have hinj : Function.Injective encode := by
    intro W V he
    apply Subtype.ext
    ext c
    have hb : cellBit W.val c = cellBit V.val c := by
      by_cases hc : c ∈ Set.range e
      · obtain ⟨⟨t, p⟩, rfl⟩ := hc
        exact congrArg (fun u : (T → Allowed) × (Outside → Bool) => (u.1 t).val p) he
      · exact congrArg (fun u : (T → Allowed) × (Outside → Bool) => u.2 ⟨c, hc⟩) he
    have ht := congrArg (fun b : Bool => b = true) hb
    exact Iff.of_eq (by simpa only [cellBit, decide_eq_true_eq] using ht)
  have hAllowed : Fintype.card Allowed = 2 ^ Fintype.card P - 1 := by
    change Fintype.card { p : P → Bool // ¬ p = bad } = _
    rw [Fintype.card_subtype_compl (fun p : P → Bool => p = bad),
      Fintype.card_subtype_eq bad, Fintype.card_fun, Fintype.card_bool]
  have hInside : Fintype.card { c : C // c ∈ Set.range e } =
      Fintype.card T * Fintype.card P :=
    (Fintype.card_congr (Equiv.ofInjective e e.injective)).symm.trans
      (Fintype.card_prod T P)
  have hOutside : Fintype.card Outside =
      Fintype.card C - Fintype.card T * Fintype.card P := by
    change Fintype.card { c : C // ¬ c ∈ Set.range e } = _
    rw [Fintype.card_subtype_compl (fun c : C => c ∈ Set.range e), hInside]
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, hAllowed,
    hOutside, Fintype.card_bool] using Fintype.card_le_of_injective encode hinj

private abbrev RectTile (n : ℕ) := Fin (n / 3) × Fin (n / 4)

private def tileRow {n : ℕ} (t : RectTile n) (i : Fin 3) : Fin n :=
  ⟨3 * t.1.val + i.val, by
    have ht := t.1.isLt
    have hi := i.isLt
    omega⟩

private def tileCol {n : ℕ} (t : RectTile n) (j : Fin 4) : Fin n :=
  ⟨4 * t.2.val + j.val, by
    have ht := t.2.isLt
    have hj := j.isLt
    omega⟩

/-- Indices 0 through 3 read the middle row. Indices 4 through 7 read above and below. -/
private def patchRow (p : Fin 8) : Fin 3 :=
  if p.val < 4 then 1 else if p.val < 6 then 0 else 2

private def patchCol (p : Fin 8) : Fin 4 :=
  if h : p.val < 4 then ⟨p.val, h⟩ else if p.val % 2 = 0 then 1 else 2

private def tilePatch (n : ℕ) : RectTile n × Fin 8 ↪ LewisWon43Cell n where
  toFun x := (tileRow x.1 (patchRow x.2), tileCol x.1 (patchCol x.2))
  inj' := by
    rintro ⟨a, p⟩ ⟨b, q⟩ h
    have hr := congrArg (fun c : LewisWon43Cell n => c.1.val) h
    have hc := congrArg (fun c : LewisWon43Cell n => c.2.val) h
    change 3 * a.1.val + (patchRow p).val = 3 * b.1.val + (patchRow q).val at hr
    change 4 * a.2.val + (patchCol p).val = 4 * b.2.val + (patchCol q).val at hc
    have hp₁ := (patchRow p).isLt
    have hq₁ := (patchRow q).isLt
    have hp₂ := (patchCol p).isLt
    have hq₂ := (patchCol q).isLt
    have ha₁ : a.1 = b.1 := Fin.ext (by omega)
    have ha₂ : a.2 = b.2 := Fin.ext (by omega)
    have hpq₁ : patchRow p = patchRow q := Fin.ext (by omega)
    have hpq₂ : patchCol p = patchCol q := Fin.ext (by omega)
    have ht : ∀ x y : Fin 8, patchRow x = patchRow y → patchCol x = patchCol y → x = y := by
      decide
    exact Prod.ext (Prod.ext ha₁ ha₂) (ht p q hpq₁ hpq₂)

private def forbiddenBits (p : Fin 8) : Bool := decide (p = 1 ∨ p = 2)

private theorem avoids_tilePatch {n : ℕ} {W R : Finset (LewisWon43Cell n)}
    (h : LewisWon43IsComplete W R) (t : RectTile n) :
    (fun p => cellBit W (tilePatch n (t, p))) ≠ forbiddenBits := by
  intro he
  have white (p : Fin 8) (hp : forbiddenBits p = true) : tilePatch n (t, p) ∈ W := by
    have hb := (congrFun he p).trans hp
    simpa [cellBit] using hb
  have black (p : Fin 8) (hp : forbiddenBits p = false) : tilePatch n (t, p) ∉ W := by
    have hb := (congrFun he p).trans hp
    intro hw
    change cellBit W (tilePatch n (t, p)) = false at hb
    simp [cellBit, hw] at hb
  have hu : (tileRow t 0).val + 1 = (tileRow t 1).val := by
    change 3 * t.1.val + 0 + 1 = 3 * t.1.val + 1
    omega
  have hv : (tileRow t 1).val + 1 = (tileRow t 2).val := by
    change 3 * t.1.val + 1 + 1 = 3 * t.1.val + 2
    omega
  have hj : (tileCol t 1).val + 1 = (tileCol t 2).val := by
    change 4 * t.2.val + 1 + 1 = 4 * t.2.val + 2
    omega
  have hw₁ : (tileRow t 1, tileCol t 1) ∈ W := white 1 (by decide)
  have hw₂ : (tileRow t 1, tileCol t 2) ∈ W := white 2 (by decide)
  have blackAt (p : Fin 8) (i : Fin 3) (j : Fin 4)
      (hi : patchRow p = i) (hj : patchCol p = j)
      (hp : forbiddenBits p = false) : (tileRow t i, tileCol t j) ∉ W := by
    have hb := black p hp
    change (tileRow t (patchRow p), tileCol t (patchCol p)) ∉ W at hb
    rwa [hi, hj] at hb
  have hb₁ := blackAt 4 0 1 (by decide) (by decide) (by decide)
  have hb₂ := blackAt 6 2 1 (by decide) (by decide) (by decide)
  have hb₃ := blackAt 5 0 2 (by decide) (by decide) (by decide)
  have hb₄ := blackAt 7 2 2 (by decide) (by decide) (by decide)
  exact isolated_pair_obstruction hu hv hj hw₁ hw₂ hb₁ hb₂ hb₃ hb₄ h

theorem tile_patch_fits (n : ℕ) : ((n / 3) * (n / 4)) * 8 ≤ n * n := by
  classical
  simpa only [RectTile, LewisWon43Cell, Fintype.card_prod, Fintype.card_fin] using
    Fintype.card_le_of_injective (tilePatch n) (tilePatch n).injective

/-- Each disjoint tile permits at most 255 assignments to its eight prescribed cells. -/
theorem tile_count (n : ℕ) :
    LewisWon43AdmittingCount n ≤
      255 ^ ((n / 3) * (n / 4)) * 2 ^ (n * n - ((n / 3) * (n / 4)) * 8) := by
  classical
  have h := card_avoiding_bits (tilePatch n) forbiddenBits (admittingBoards n) (by
    intro W hW t
    obtain ⟨R, hR⟩ := mem_admittingBoards.mp hW
    exact avoids_tilePatch hR t)
  simpa only [card_admittingBoards, RectTile, LewisWon43Cell, Fintype.card_prod, Fintype.card_fin,
    show (2 : ℕ) ^ 8 - 1 = 255 by decide] using h

abbrev SquareIndex (n k : ℕ) := Fin ((n + 1) / (k + 1))
abbrev SquareTile (n k : ℕ) := SquareIndex n k × SquareIndex n k

private def squareAxis {n k : ℕ} (a : SquareIndex n k) (i : Fin k) : Fin n :=
  ⟨a.val * (k + 1) + i.val, by
    have hcap := Nat.div_mul_le_self (n + 1) (k + 1)
    have ha : a.val + 1 ≤ (n + 1) / (k + 1) := a.isLt
    have ht := Nat.mul_le_mul_right (k + 1) ha
    rw [Nat.add_mul, Nat.one_mul] at ht
    have hi := i.isLt
    omega⟩

private theorem squareAxis_lt_gap {n k : ℕ} (a : SquareIndex n k) (i : Fin k) :
    (squareAxis (n := n) a i).val < a.val * (k + 1) + k := by
  change a.val * (k + 1) + i.val < a.val * (k + 1) + k
  have hi := i.isLt
  omega

private theorem gap_lt_squareAxis {n k : ℕ} {a b : SquareIndex n k}
    (hab : a < b) (j : Fin k) : a.val * (k + 1) + k < (squareAxis (n := n) b j).val := by
  have hlt : a.val + 1 ≤ b.val := hab
  have h := Nat.mul_le_mul_right (k + 1) hlt
  rw [Nat.add_mul, Nat.one_mul] at h
  change a.val * (k + 1) + k < b.val * (k + 1) + j.val
  omega

private theorem squareAxis_lt_of_lt {n k : ℕ} {a b : SquareIndex n k}
    (h : a < b) (i j : Fin k) : squareAxis (n := n) a i < squareAxis (n := n) b j :=
  (squareAxis_lt_gap (n := n) a i).trans (gap_lt_squareAxis (n := n) h j)

private theorem squareAxis_le_iff {n k : ℕ} (a : SquareIndex n k) (i j : Fin k) :
    squareAxis (n := n) a i ≤ squareAxis (n := n) a j ↔ i ≤ j := by
  change (a.val * (k + 1) + i.val ≤ a.val * (k + 1) + j.val) ↔ i.val ≤ j.val
  omega

private theorem squareAxis_eq {n k : ℕ} {a b : SquareIndex n k} {i j : Fin k}
    (h : squareAxis (n := n) a i = squareAxis (n := n) b j) : a = b ∧ i = j := by
  rcases lt_trichotomy a b with hlt | heq | hgt
  · exact ((ne_of_lt (squareAxis_lt_of_lt (n := n) hlt i j)) h).elim
  · subst b
    exact ⟨rfl, le_antisymm ((squareAxis_le_iff (n := n) a i j).mp h.le)
      ((squareAxis_le_iff (n := n) a j i).mp h.ge)⟩
  · exact ((ne_of_lt (squareAxis_lt_of_lt (n := n) hgt j i)) h.symm).elim

private theorem squareAxis_min {n k : ℕ} (a : SquareIndex n k) (i j : Fin k) :
    min (squareAxis (n := n) a i) (squareAxis (n := n) a j) = squareAxis (n := n) a (min i j) := by
  rcases le_total i j with h | h
  · rw [min_eq_left ((squareAxis_le_iff (n := n) a i j).mpr h), min_eq_left h]
  · rw [min_eq_right ((squareAxis_le_iff (n := n) a j i).mpr h), min_eq_right h]

private theorem squareAxis_max {n k : ℕ} (a : SquareIndex n k) (i j : Fin k) :
    max (squareAxis (n := n) a i) (squareAxis (n := n) a j) = squareAxis (n := n) a (max i j) := by
  rcases le_total i j with h | h
  · rw [max_eq_right ((squareAxis_le_iff (n := n) a i j).mpr h), max_eq_right h]
  · rw [max_eq_left ((squareAxis_le_iff (n := n) a j i).mpr h), max_eq_left h]

private theorem squareAxis_preimage {n k : ℕ} (a : SquareIndex n k) {i j : Fin k}
    {t : Fin n} (hlo : squareAxis (n := n) a i ≤ t) (hhi : t ≤ squareAxis (n := n) a j) :
    ∃ l : Fin k, squareAxis (n := n) a l = t := by
  change a.val * (k + 1) + i.val ≤ t.val at hlo
  change t.val ≤ a.val * (k + 1) + j.val at hhi
  let l : Fin k := ⟨t.val - a.val * (k + 1), by have hj := j.isLt; omega⟩
  refine ⟨l, Fin.ext ?_⟩
  change a.val * (k + 1) + (t.val - a.val * (k + 1)) = t.val
  omega

private theorem squareAxis_gap_not_covered {n k : ℕ}
    (a b : SquareIndex n k) (j : Fin k) :
    a.val * (k + 1) + k ≠ (squareAxis (n := n) b j).val := by
  rcases lt_trichotomy a b with h | h | h
  · exact ne_of_lt (gap_lt_squareAxis (n := n) h j)
  · subst b
    exact ne_of_gt (squareAxis_lt_gap (n := n) a j)
  · have hval : (squareAxis (n := n) b j).val < (squareAxis (n := n) a j).val :=
      squareAxis_lt_of_lt (n := n) h j j
    exact ne_of_gt (hval.trans (squareAxis_lt_gap (n := n) a j))

private theorem squareAxis_no_cross {n k : ℕ} {a b : SquareIndex n k} {i j : Fin k}
    (h : ∀ t : Fin n, min (squareAxis (n := n) a i) (squareAxis (n := n) b j) ≤ t →
      t ≤ max (squareAxis (n := n) a i) (squareAxis (n := n) b j) →
      ∃ (c : SquareIndex n k) (l : Fin k), squareAxis (n := n) c l = t) :
    a = b := by
  rcases lt_trichotomy a b with hlt | heq | hgt
  · have hgap := gap_lt_squareAxis (n := n) hlt j
    let t : Fin n := ⟨a.val * (k + 1) + k, hgap.trans (squareAxis (n := n) b j).isLt⟩
    have hb : min (squareAxis (n := n) a i) (squareAxis (n := n) b j) ≤ t ∧
        t ≤ max (squareAxis (n := n) a i) (squareAxis (n := n) b j) :=
      between_of_le (show squareAxis (n := n) a i ≤ t from
        (squareAxis_lt_gap (n := n) a i).le) (show t ≤ squareAxis (n := n) b j from hgap.le)
    obtain ⟨c, l, hc⟩ := h t hb.1 hb.2
    exact (squareAxis_gap_not_covered (n := n) a c l (congrArg Fin.val hc).symm).elim
  · exact heq
  · have hgap := gap_lt_squareAxis (n := n) hgt i
    let t : Fin n := ⟨b.val * (k + 1) + k, hgap.trans (squareAxis (n := n) a i).isLt⟩
    have hb : min (squareAxis (n := n) a i) (squareAxis (n := n) b j) ≤ t ∧
        t ≤ max (squareAxis (n := n) a i) (squareAxis (n := n) b j) :=
      between_of_ge (show squareAxis (n := n) b j ≤ t from
        (squareAxis_lt_gap (n := n) b j).le) (show t ≤ squareAxis (n := n) a i from hgap.le)
    obtain ⟨c, l, hc⟩ := h t hb.1 hb.2
    exact (squareAxis_gap_not_covered (n := n) b c l (congrArg Fin.val hc).symm).elim

def squarePlace {n k : ℕ} (b : SquareTile n k) (c : LewisWon43Cell k) :
    LewisWon43Cell n :=
  (squareAxis b.1 c.1, squareAxis b.2 c.2)

private theorem squarePlace_eq {n k : ℕ} {b b' : SquareTile n k}
    {c d : LewisWon43Cell k} (h : squarePlace b c = squarePlace b' d) :
    b = b' ∧ c = d := by
  have h₁ : squareAxis (n := n) b.1 c.1 = squareAxis (n := n) b'.1 d.1 :=
    congrArg Prod.fst h
  have h₂ : squareAxis (n := n) b.2 c.2 = squareAxis (n := n) b'.2 d.2 :=
    congrArg Prod.snd h
  obtain ⟨hrow, hi⟩ := squareAxis_eq h₁
  obtain ⟨hcol, hj⟩ := squareAxis_eq h₂
  exact ⟨Prod.ext hrow hcol, Prod.ext hi hj⟩

/-- Cells outside the embedded squares are black. -/
noncomputable def assembled {n k : ℕ} (W : SquareTile n k → Finset (LewisWon43Cell k)) :
    Finset (LewisWon43Cell n) := by
  classical
  exact Finset.univ.filter fun c => ∃ b x, x ∈ W b ∧ squarePlace b x = c

theorem mem_assembled {n k : ℕ} {W : SquareTile n k → Finset (LewisWon43Cell k)}
    {c : LewisWon43Cell n} :
    c ∈ assembled W ↔ ∃ b x, x ∈ W b ∧ squarePlace b x = c := by
  classical
  simp [assembled]

theorem mem_place_assembled {n k : ℕ} {W : SquareTile n k → Finset (LewisWon43Cell k)}
    {b : SquareTile n k} {c : LewisWon43Cell k} :
    squarePlace b c ∈ assembled W ↔ c ∈ W b := by
  constructor
  · rintro h
    obtain ⟨a, d, hd, he⟩ := mem_assembled.mp h
    obtain ⟨rfl, rfl⟩ := squarePlace_eq he
    exact hd
  · intro h
    exact mem_assembled.mpr ⟨b, c, h, rfl⟩

private theorem squareAxis_interval_iff {n k : ℕ} (a : SquareIndex n k)
    {i j : Fin k} {P : Fin n → Prop} {Q : Fin k → Prop}
    (h : ∀ l, P (squareAxis a l) ↔ Q l) :
    (∀ t, min (squareAxis a i) (squareAxis a j) ≤ t →
      t ≤ max (squareAxis a i) (squareAxis a j) → P t) ↔
      ∀ l, min i j ≤ l → l ≤ max i j → Q l := by
  rw [squareAxis_min, squareAxis_max]
  constructor
  · intro H l hlo hhi
    exact (h l).mp (H (squareAxis a l)
      ((squareAxis_le_iff a _ _).mpr hlo) ((squareAxis_le_iff a _ _).mpr hhi))
  · intro H t hlo hhi
    obtain ⟨l, rfl⟩ := squareAxis_preimage a hlo hhi
    exact (h l).mpr (H l ((squareAxis_le_iff a _ _).mp hlo) ((squareAxis_le_iff a _ _).mp hhi))

private theorem across_in_square {n k : ℕ} {W : SquareTile n k → Finset (LewisWon43Cell k)}
    {b : SquareTile n k} {c d : LewisWon43Cell k} :
    LewisWon43SameAcross (assembled W) (squarePlace b c) (squarePlace b d) ↔
      LewisWon43SameAcross (W b) c d := by
  unfold LewisWon43SameAcross
  refine and_congr ?_ ?_
  · exact ⟨fun h => (squareAxis_eq h).2, congrArg (squareAxis b.1)⟩
  · exact squareAxis_interval_iff b.2 (i := c.2) (j := d.2)
      (fun l => mem_place_assembled (W := W) (b := b) (c := (c.1, l)))

private theorem down_in_square {n k : ℕ} {W : SquareTile n k → Finset (LewisWon43Cell k)}
    {b : SquareTile n k} {c d : LewisWon43Cell k} :
    LewisWon43SameDown (assembled W) (squarePlace b c) (squarePlace b d) ↔
      LewisWon43SameDown (W b) c d := by
  unfold LewisWon43SameDown
  refine and_congr ?_ ?_
  · exact ⟨fun h => (squareAxis_eq h).2, congrArg (squareAxis b.2)⟩
  · exact squareAxis_interval_iff b.1 (i := c.1) (j := d.1)
      (fun l => mem_place_assembled (W := W) (b := b) (c := (l, c.2)))

private theorem across_same_square {n k : ℕ} {W : SquareTile n k → Finset (LewisWon43Cell k)}
    {b b' : SquareTile n k} {c d : LewisWon43Cell k}
    (h : LewisWon43SameAcross (assembled W) (squarePlace b c) (squarePlace b' d)) : b = b' := by
  have hr : b.1 = b'.1 := (squareAxis_eq h.1).1
  have hc : b.2 = b'.2 := by
    apply squareAxis_no_cross (n := n) (i := c.2) (j := d.2)
    intro t hlo hhi
    obtain ⟨a, x, _, he⟩ := mem_assembled.mp (h.2 t hlo hhi)
    exact ⟨a.2, x.2, congrArg Prod.snd he⟩
  exact Prod.ext hr hc

private theorem down_same_square {n k : ℕ} {W : SquareTile n k → Finset (LewisWon43Cell k)}
    {b b' : SquareTile n k} {c d : LewisWon43Cell k}
    (h : LewisWon43SameDown (assembled W) (squarePlace b c) (squarePlace b' d)) : b = b' := by
  have hc : b.2 = b'.2 := (squareAxis_eq h.1).1
  have hr : b.1 = b'.1 := by
    apply squareAxis_no_cross (n := n) (i := c.1) (j := d.1)
    intro t hlo hhi
    obtain ⟨a, x, _, he⟩ := mem_assembled.mp (h.2 t hlo hhi)
    exact ⟨a.1, x.1, congrArg Prod.fst he⟩
  exact Prod.ext hr hc

/-- Full black rows and columns between tiles preserve each tile's complete placement. -/
theorem complete_assembled {n k : ℕ} {W R : SquareTile n k → Finset (LewisWon43Cell k)}
    (h : ∀ b, LewisWon43IsComplete (W b) (R b)) :
    LewisWon43IsComplete (assembled W) (assembled R) := by
  constructor
  · intro c hc
    obtain ⟨b, x, hx, rfl⟩ := mem_assembled.mp hc
    exact mem_place_assembled.mpr ((h b).1 hx)
  · intro c hc
    obtain ⟨b, x, hx, rfl⟩ := mem_assembled.mp hc
    obtain ⟨ha, hd⟩ := (h b).2 x hx
    constructor
    · obtain ⟨r, hr, hu⟩ := ha
      refine ⟨squarePlace b r,
        ⟨mem_place_assembled.mpr hr.1, across_in_square.mpr hr.2⟩, ?_⟩
      intro y hy
      obtain ⟨b', z, hz, rfl⟩ := mem_assembled.mp hy.1
      have he := across_same_square hy.2
      subst b'
      exact congrArg (squarePlace b) (hu z ⟨hz, across_in_square.mp hy.2⟩)
    · obtain ⟨r, hr, hu⟩ := hd
      refine ⟨squarePlace b r,
        ⟨mem_place_assembled.mpr hr.1, down_in_square.mpr hr.2⟩, ?_⟩
      intro y hy
      obtain ⟨b', z, hz, rfl⟩ := mem_assembled.mp hy.1
      have he := down_same_square hy.2
      subst b'
      exact congrArg (squarePlace b) (hu z ⟨hz, down_in_square.mp hy.2⟩)

/-- An ordered family of admissible square boards can be recovered from the assembled board. -/
theorem square_packing_count (n k : ℕ) :
    LewisWon43AdmittingCount k ^ (((n + 1) / (k + 1)) ^ 2) ≤
      LewisWon43AdmittingCount n := by
  classical
  let encode : (SquareTile n k → ↑(admittingBoards k)) → ↑(admittingBoards n) := fun F => by
    refine ⟨assembled (fun b => (F b).val), mem_admittingBoards.mpr ?_⟩
    have h (b : SquareTile n k) : ∃ R, LewisWon43IsComplete (F b).val R :=
      mem_admittingBoards.mp (F b).property
    choose R hR using h
    exact ⟨assembled R, complete_assembled hR⟩
  have hinj : Function.Injective encode := by
    intro F G h
    have he : assembled (fun b => (F b).val) = assembled (fun b => (G b).val) :=
      congrArg Subtype.val h
    funext b
    apply Subtype.ext
    ext c
    calc
      c ∈ (F b).val ↔ squarePlace b c ∈ assembled (fun a => (F a).val) :=
        (mem_place_assembled (n := n) (k := k) (W := fun a => (F a).val)
          (b := b) (c := c)).symm
      _ ↔ squarePlace b c ∈ assembled (fun a => (G a).val) := by rw [he]
      _ ↔ c ∈ (G b).val :=
        mem_place_assembled (n := n) (k := k) (W := fun a => (G a).val) (b := b) (c := c)
  simpa only [Fintype.card_fun, Fintype.card_coe, Fintype.card_prod, Fintype.card_fin,
    SquareTile, SquareIndex, card_admittingBoards, pow_two] using Fintype.card_le_of_injective encode hinj


open Filter

/-- A fixed shift in the numerator does not affect the limit of the floor ratio. -/
theorem tendsto_floor_ratio (s d : ℕ) (hd : 0 < d) :
    Tendsto (fun n : ℕ => (↑((n + s) / d) : ℝ) / (n : ℝ)) atTop (nhds (1 / (d : ℝ))) := by
  have hInv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hConst : Tendsto (fun _ : ℕ => (1 : ℝ) / (d : ℝ)) atTop (nhds (1 / (d : ℝ))) :=
    tendsto_const_nhds
  have hShift : Tendsto (fun _ : ℕ => (s : ℝ) / (d : ℝ)) atTop (nhds ((s : ℝ) / (d : ℝ))) :=
    tendsto_const_nhds
  have hLower : Tendsto (fun n : ℕ => 1 / (d : ℝ) - (n : ℝ)⁻¹) atTop
      (nhds (1 / (d : ℝ))) := by
    simpa only [sub_zero] using hConst.sub hInv
  have hUpper : Tendsto (fun n : ℕ => 1 / (d : ℝ) + ((s : ℝ) / (d : ℝ)) * (n : ℝ)⁻¹)
      atTop (nhds (1 / (d : ℝ))) := by
    simpa only [mul_zero, add_zero] using hConst.add (hShift.mul hInv)
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hsR : 0 ≤ (s : ℝ) := by positivity
  have hBounds (n : ℕ) (hn : 1 ≤ n) :
      1 / (d : ℝ) - (n : ℝ)⁻¹ ≤ (↑((n + s) / d) : ℝ) / (n : ℝ) ∧
      (↑((n + s) / d) : ℝ) / (n : ℝ) ≤ 1 / (d : ℝ) + ((s : ℝ) / (d : ℝ)) * (n : ℝ)⁻¹ := by
    have hnN : 0 < n := hn
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hnN
    let q : ℕ := (n + s) / d
    have hqLo : q * d ≤ n + s := Nat.div_mul_le_self (n + s) d
    have hqHi : n + s < (q + 1) * d := by
      have he := Nat.mod_add_div (n + s) d
      have hr := Nat.mod_lt (n + s) hd
      have hf : (n + s) % d + q * d = n + s := by
        rw [Nat.mul_comm q d]
        exact he
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have hqLoR : (q : ℝ) * (d : ℝ) ≤ (n : ℝ) + (s : ℝ) := by exact_mod_cast hqLo
    have hqHiR : (n : ℝ) + (s : ℝ) < ((q : ℝ) + 1) * (d : ℝ) := by exact_mod_cast hqHi
    have hqLower : (n : ℝ) / (d : ℝ) - 1 ≤ (q : ℝ) := by
      apply sub_le_iff_le_add.mpr
      apply (div_le_iff₀ hdR).mpr
      linarith
    have hqUpper : (q : ℝ) ≤ ((n : ℝ) + (s : ℝ)) / (d : ℝ) :=
      (le_div_iff₀ hdR).mpr hqLoR
    have hRewriteLo : 1 / (d : ℝ) - (n : ℝ)⁻¹ = ((n : ℝ) / (d : ℝ) - 1) / (n : ℝ) := by
      field_simp [hdR.ne', hnR.ne'] <;> ring
    have hRewriteHi :
        1 / (d : ℝ) + ((s : ℝ) / (d : ℝ)) * (n : ℝ)⁻¹ =
          (((n : ℝ) + (s : ℝ)) / (d : ℝ)) / (n : ℝ) := by
      field_simp [hdR.ne', hnR.ne'] <;> ring
    rw [hRewriteLo, hRewriteHi]
    exact ⟨div_le_div_of_nonneg_right hqLower hnR.le, div_le_div_of_nonneg_right hqUpper hnR.le⟩
  exact hLower.squeeze' hUpper
    ((eventually_ge_atTop 1).mono fun n hn => (hBounds n hn).1)
    ((eventually_ge_atTop 1).mono fun n hn => (hBounds n hn).2)

/-- Every strict lower bound on the supremum has a witness in the family of lower limits. -/
theorem tendsto_csSup_of_bounds {u upper : ℕ → ℝ} {S : Set ℝ} {lower : ℝ → ℕ → ℝ}
    (hS : S.Nonempty) (hB : BddAbove S)
    (hLower : ∀ a ∈ S, Tendsto (lower a) atTop (nhds a))
    (hLowerLe : ∀ a ∈ S, ∀ᶠ n in atTop, lower a n ≤ u n)
    (hUpper : Tendsto upper atTop (nhds (sSup S)))
    (hLeUpper : ∀ᶠ n in atTop, u n ≤ upper n) :
    Tendsto u atTop (nhds (sSup S)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨b, hb, hab⟩ := (lt_csSup_iff hB hS).mp ha
    have h := (tendsto_order.mp (hLower b hb)).1 a hab
    exact (h.and (hLowerLe b hb)).mono fun _ hn => hn.1.trans_le hn.2
  · intro a ha
    have h := (tendsto_order.mp hUpper).2 a ha
    exact (hLeUpper.and h).mono fun _ hn => hn.1.trans_lt hn.2

theorem wishpool_solution : wishpool_target_prop := by
  classical
  let logCount (n : ℕ) : ℝ := Real.log (LewisWon43AdmittingCount n : ℝ)
  let normalized (n : ℕ) : ℝ := logCount n / (n : ℝ) ^ 2
  let shifted (k : ℕ) : ℝ := logCount k / ((k : ℝ) + 1) ^ 2
  let rates : Set ℝ := {x | ∃ k : ℕ, 0 < k ∧ x = shifted k}
  have hCountPos (n : ℕ) : 0 < (LewisWon43AdmittingCount n : ℝ) := by
    exact_mod_cast admittingCount_pos n
  have hTwoPos : (0 : ℝ) < 2 := by norm_num
  have hLogTwo : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hPositive : Filter.Eventually (fun n : ℕ => 1 ≤ n) Filter.atTop :=
    Filter.eventually_ge_atTop 1
  have hNatPos {n : ℕ} (hn : 1 ≤ n) : 0 < (n : ℝ) := by
    exact_mod_cast (show 0 < n from hn)
  have hRates : rates.Nonempty := ⟨shifted 1, 1, Nat.succ_pos 0, rfl⟩
  have hBounded : BddAbove rates := by
    refine ⟨Real.log 2, ?_⟩
    intro a ha
    change ∃ k : ℕ, 0 < k ∧ a = shifted k at ha
    obtain ⟨k, _, rfl⟩ := ha
    have hCount : (LewisWon43AdmittingCount k : ℝ) ≤ (2 : ℝ) ^ (k * k) := by
      exact_mod_cast admittingCount_le_all k
    have hSquare : (k : ℝ) ^ 2 ≤ ((k : ℝ) + 1) ^ 2 := by
      have hk : 0 ≤ (k : ℝ) := by positivity
      nlinarith only [hk]
    change logCount k / ((k : ℝ) + 1) ^ 2 ≤ Real.log 2
    apply (div_le_iff₀ (by positivity : 0 < ((k : ℝ) + 1) ^ 2)).2
    calc
      logCount k ≤ Real.log ((2 : ℝ) ^ (k * k)) :=
        Real.log_le_log (hCountPos k) hCount
      _ = (k : ℝ) ^ 2 * Real.log 2 := by rw [Real.log_pow, Nat.cast_mul, pow_two]
      _ ≤ ((k : ℝ) + 1) ^ 2 * Real.log 2 := mul_le_mul_of_nonneg_right hSquare hLogTwo
      _ = Real.log 2 * ((k : ℝ) + 1) ^ 2 := mul_comm _ _

  let packingRate (k n : ℕ) : ℝ :=
    ((((n + 1) / (k + 1) : ℕ) : ℝ) / (n : ℝ)) ^ 2 * logCount k
  have hPackingLe (k n : ℕ) : packingRate k n ≤ normalized n := by
    have hCount : (LewisWon43AdmittingCount k : ℝ) ^ (((n + 1) / (k + 1)) ^ 2) ≤
        (LewisWon43AdmittingCount n : ℝ) := by
      exact_mod_cast square_packing_count n k
    have hLog := Real.log_le_log (pow_pos (hCountPos k) _) hCount
    simp only [Real.log_pow, Nat.cast_pow] at hLog
    change ((((n + 1) / (k + 1) : ℕ) : ℝ) / (n : ℝ)) ^ 2 * logCount k ≤
      logCount n / (n : ℝ) ^ 2
    rw [div_pow, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hLog (sq_nonneg _)
  have hPackingLimit (k : ℕ) :
      Filter.Tendsto (packingRate k) Filter.atTop (nhds (shifted k)) := by
    have hLog : Filter.Tendsto (fun _ : ℕ => logCount k) Filter.atTop (nhds (logCount k)) :=
      tendsto_const_nhds
    have hValue : (1 / ((k + 1 : ℕ) : ℝ)) ^ 2 * logCount k = shifted k := by
      change (1 / ((k + 1 : ℕ) : ℝ)) ^ 2 * logCount k = logCount k / ((k : ℝ) + 1) ^ 2
      rw [Nat.cast_add, Nat.cast_one, div_pow, one_pow, one_div, inv_mul_eq_div]
    have hRatio := tendsto_floor_ratio 1 (k + 1) (Nat.succ_pos k)
    simpa only [packingRate, hValue] using (hRatio.pow 2).mul hLog
  have hLowerExists (a : ℝ) (ha : a ∈ rates) :
      ∃ f : ℕ → ℝ, Filter.Tendsto f Filter.atTop (nhds a) ∧
        Filter.Eventually (fun n => f n ≤ normalized n) Filter.atTop := by
    change ∃ k : ℕ, 0 < k ∧ a = shifted k at ha
    obtain ⟨k, _, rfl⟩ := ha
    exact ⟨packingRate k, hPackingLimit k, Filter.Eventually.of_forall (hPackingLe k)⟩
  let lower (a : ℝ) : ℕ → ℝ :=
    if ha : a ∈ rates then Classical.choose (hLowerExists a ha) else fun _ => 0
  have hLower (a : ℝ) (ha : a ∈ rates) :
      Filter.Tendsto (lower a) Filter.atTop (nhds a) ∧
        Filter.Eventually (fun n => lower a n ≤ normalized n) Filter.atTop := by
    simpa only [lower, dif_pos ha] using Classical.choose_spec (hLowerExists a ha)

  let upper (n : ℕ) : ℝ := (1 + (n : ℝ)⁻¹) ^ 2 * sSup rates
  have hInv : Filter.Tendsto (fun n : ℕ => (n : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hOne : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds 1) := tendsto_const_nhds
  have hSup : Filter.Tendsto (fun _ : ℕ => sSup rates) Filter.atTop (nhds (sSup rates)) :=
    tendsto_const_nhds
  have hUpperLimit : Filter.Tendsto upper Filter.atTop (nhds (sSup rates)) := by
    simpa only [upper, add_zero, one_pow, one_mul] using ((hOne.add hInv).pow 2).mul hSup
  have hUpperLe : Filter.Eventually (fun n => normalized n ≤ upper n) Filter.atTop := by
    refine hPositive.mono fun n hn => ?_
    have hRate : shifted n ≤ sSup rates :=
      le_csSup hBounded (show shifted n ∈ rates from ⟨n, hn, rfl⟩)
    have hnR := hNatPos hn
    have hn1 : 0 < (n : ℝ) + 1 := by positivity
    have hEq : normalized n = (1 + (n : ℝ)⁻¹) ^ 2 * shifted n := by
      dsimp only [normalized, shifted]
      field_simp [hnR.ne', hn1.ne'] <;> ring
    rw [hEq]
    exact mul_le_mul_of_nonneg_left hRate (sq_nonneg _)
  have hNormalized : Filter.Tendsto normalized Filter.atTop (nhds (sSup rates)) :=
    tendsto_csSup_of_bounds (lower := lower) hRates hBounded
      (fun a ha => (hLower a ha).1) (fun a ha => (hLower a ha).2) hUpperLimit hUpperLe

  let loss (n : ℕ) : ℝ := Real.log 2 - normalized n
  have hLogConst : Filter.Tendsto (fun _ : ℕ => Real.log 2) Filter.atTop (nhds (Real.log 2)) :=
    tendsto_const_nhds
  have hLoss : Filter.Tendsto loss Filter.atTop (nhds (Real.log 2 - sSup rates)) :=
    hLogConst.sub hNormalized
  have hLossEq (n : ℕ) (hn : 0 < (n : ℝ)) :
      loss n = ((n : ℝ) ^ 2 * Real.log 2 - logCount n) / (n : ℝ) ^ 2 := by
    dsimp only [loss, normalized]
    field_simp [hn.ne'] <;> ring
  have hFractionEq : Filter.EventuallyEq Filter.atTop loss
      (fun n : ℕ => (-Real.log (LewisWon43AdmittingFraction n)) / (n : ℝ) ^ 2) := by
    refine hPositive.mono fun n hn => ?_
    change loss n = (-Real.log (LewisWon43AdmittingFraction n)) / (n : ℝ) ^ 2
    rw [hLossEq n (hNatPos hn), LewisWon43AdmittingFraction,
      Real.log_div (hCountPos n).ne' (pow_ne_zero _ hTwoPos.ne'), Real.log_pow, Nat.cast_mul]
    dsimp only [logCount]
    ring

  have hChecker : Filter.Eventually (fun n => Real.log 2 / 2 ≤ normalized n) Filter.atTop := by
    refine hPositive.mono fun n hn => ?_
    have hCount : (2 : ℝ) ^ ((n * n + 1) / 2) ≤ (LewisWon43AdmittingCount n : ℝ) := by
      exact_mod_cast checkerboard_count n
    have hLog : (((n * n + 1) / 2 : ℕ) : ℝ) * Real.log 2 ≤ logCount n := by
      simpa only [Real.log_pow, logCount] using
        Real.log_le_log (pow_pos hTwoPos _) hCount
    have hAreaNat : n * n ≤ 2 * ((n * n + 1) / 2) := by omega
    have hArea : (n : ℝ) ^ 2 ≤ 2 * (((n * n + 1) / 2 : ℕ) : ℝ) := by
      rw [pow_two]
      exact_mod_cast hAreaNat
    have hHalf : (n : ℝ) ^ 2 / 2 ≤ (((n * n + 1) / 2 : ℕ) : ℝ) := by
      apply (div_le_iff₀ hTwoPos).2
      rw [mul_comm _ (2 : ℝ)]
      exact hArea
    change Real.log 2 / 2 ≤ logCount n / (n : ℝ) ^ 2
    apply (le_div_iff₀ (pow_pos (hNatPos hn) 2)).2
    calc
      Real.log 2 / 2 * (n : ℝ) ^ 2 = ((n : ℝ) ^ 2 / 2) * Real.log 2 := by ring
      _ ≤ logCount n := (mul_le_mul_of_nonneg_right hHalf hLogTwo).trans hLog
  have hHalfLimit :
      Filter.Tendsto (fun _ : ℕ => Real.log 2 / 2) Filter.atTop (nhds (Real.log 2 / 2)) :=
    tendsto_const_nhds
  have hSupLower : Real.log 2 / 2 ≤ sSup rates :=
    le_of_tendsto_of_tendsto hHalfLimit hNormalized hChecker
  have hConstantUpper : Real.log 2 - sSup rates ≤ Real.log 2 / 2 := by
    linarith only [hSupLower]

  let obstruction : ℝ := -Real.log (255 / 256 : ℝ)
  let tileRate (n : ℕ) : ℝ :=
    obstruction * ((((n / 3 : ℕ) : ℝ) / (n : ℝ)) * (((n / 4 : ℕ) : ℝ) / (n : ℝ)))
  have h255 : (0 : ℝ) < 255 := by norm_num
  have hObstruction : obstruction = 8 * Real.log 2 - Real.log 255 := by
    change -Real.log (255 / 256 : ℝ) = 8 * Real.log 2 - Real.log 255
    rw [Real.log_div h255.ne' (by norm_num : (256 : ℝ) ≠ 0),
      show (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) by norm_num, Real.log_pow]
    norm_num <;> ring
  have hTileLe : Filter.Eventually (fun n => tileRate n ≤ loss n) Filter.atTop := by
    refine hPositive.mono fun n hn => ?_
    let t : ℕ := (n / 3) * (n / 4)
    have hFit : t * 8 ≤ n * n := tile_patch_fits n
    have hArea : ((n * n - t * 8 : ℕ) : ℝ) = (n : ℝ) ^ 2 - (t : ℝ) * 8 := by
      simp only [Nat.cast_sub hFit, Nat.cast_mul, Nat.cast_ofNat, pow_two]
    have hCount : (LewisWon43AdmittingCount n : ℝ) ≤
        (255 : ℝ) ^ t * (2 : ℝ) ^ (n * n - t * 8) := by
      exact_mod_cast tile_count n
    have hLog := Real.log_le_log (hCountPos n) hCount
    rw [Real.log_mul (pow_ne_zero _ h255.ne') (pow_ne_zero _ hTwoPos.ne')] at hLog
    simp only [Real.log_pow, hArea] at hLog
    have hTileEq : tileRate n = (t : ℝ) * obstruction / (n : ℝ) ^ 2 := by
      dsimp only [tileRate, t]
      rw [div_mul_div_comm, ← mul_div_assoc, Nat.cast_mul, pow_two]
      ring
    have hNumerator :
        (t : ℝ) * obstruction ≤ (n : ℝ) ^ 2 * Real.log 2 - logCount n := by
      calc
        (t : ℝ) * obstruction =
            (n : ℝ) ^ 2 * Real.log 2 -
              ((t : ℝ) * Real.log 255 + ((n : ℝ) ^ 2 - (t : ℝ) * 8) * Real.log 2) := by
          rw [hObstruction]
          ring
        _ ≤ _ := sub_le_sub_left hLog _
    change tileRate n ≤ loss n
    rw [hTileEq, hLossEq n (hNatPos hn)]
    exact div_le_div_of_nonneg_right hNumerator (sq_nonneg _)
  have hThree : Filter.Tendsto (fun n : ℕ => ((n / 3 : ℕ) : ℝ) / (n : ℝ))
      Filter.atTop (nhds (1 / (3 : ℝ))) := by
    simpa only [Nat.add_zero, Nat.cast_ofNat] using
      tendsto_floor_ratio 0 3 (by decide)
  have hFour : Filter.Tendsto (fun n : ℕ => ((n / 4 : ℕ) : ℝ) / (n : ℝ))
      Filter.atTop (nhds (1 / (4 : ℝ))) := by
    simpa only [Nat.add_zero, Nat.cast_ofNat] using
      tendsto_floor_ratio 0 4 (by decide)
  have hObstructionConst :
      Filter.Tendsto (fun _ : ℕ => obstruction) Filter.atTop (nhds obstruction) :=
    tendsto_const_nhds
  have hTileValue : obstruction * ((1 / (3 : ℝ)) * (1 / (4 : ℝ))) = obstruction / 12 := by
    ring
  have hTileLimit : Filter.Tendsto tileRate Filter.atTop (nhds (obstruction / 12)) := by
    simpa only [tileRate, hTileValue] using hObstructionConst.mul (hThree.mul hFour)
  have hConstantLower : obstruction / 12 ≤ Real.log 2 - sSup rates :=
    le_of_tendsto_of_tendsto hTileLimit hLoss hTileLe
  unfold wishpool_target_prop
  exact ⟨Real.log 2 - sSup rates, rfl, hConstantLower, hConstantUpper, hLoss.congr' hFractionEq⟩
