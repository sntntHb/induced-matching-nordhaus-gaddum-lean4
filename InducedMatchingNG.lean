/-
  OP-4 (Nordhaus-Gaddum Bounds) for Induced Matchings (beta_*),
  arXiv:1805.03334v1 ("P-Matchings in Graphs: A Brief Survey with Some Open Problems",
  Example 3.1 and Section 6 Open Question 4).

  Standalone pure Lean 4.36.0 formalization (Init only, zero external imports).
-/

section InducedMatchingNG

/-! ## 1. Finite Simple Graphs and Complements -/

/-- A simple undirected loopless graph on vertex set `Fin n`. -/
structure Graph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

theorem Graph.adj_ne {n : Nat} {G : Graph n} {u v : Fin n} (h : G.adj u v = true) :
    u ≠ v := by
  intro heq
  subst heq
  rw [G.loopless] at h
  cases h

/-- The complement graph `Ḡ` on the same vertex set `Fin n`. -/
def complement {n : Nat} (G : Graph n) : Graph n where
  adj u v := if u == v then false else !(G.adj u v)
  symm u v := by
    by_cases h : u = v
    · subst h; simp
    · have h1 : (u == v) = false := beq_false_of_ne h
      have h2 : (v == u) = false := beq_false_of_ne (Ne.symm h)
      rw [h1, h2]
      simp [G.symm u v]
  loopless u := by simp

theorem complement_adj {n : Nat} (G : Graph n) {u v : Fin n} (hne : u ≠ v) :
    (complement G).adj u v = !(G.adj u v) := by
  simp [complement, hne]

theorem complement_adj_iff {n : Nat} (G : Graph n) {u v : Fin n} :
    (complement G).adj u v = true ↔ u ≠ v ∧ G.adj u v = false := by
  by_cases h : u = v
  · subst h
    simp [complement]
  · simp [complement, h]

/-- The complete graph `K_n` on `n` vertices. -/
def completeGraph (n : Nat) : Graph n where
  adj u v := !(u == v)
  symm u v := by
    by_cases h : u = v
    · subst h; simp
    · simp [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
  loopless u := by simp

/-! ## 2. Induced (Strong) Matchings and `betaStar` -/

/--
An induced (strong) matching of cardinality `k` in `G` (Example 3.1 of 1805.03334):
`k` edges `(u i, v i)` whose endpoints induce a disjoint union of `k` copies of `K_2`.
Equivalently, the `2k` endpoints are pairwise distinct and no edge of `G` connects
endpoints of distinct matching edges.
-/
structure InducedMatching {n : Nat} (G : Graph n) (k : Nat) where
  u : Fin k → Fin n
  v : Fin k → Fin n
  edge : ∀ i, G.adj (u i) (v i) = true
  no_cross : ∀ i j, i ≠ j →
    u i ≠ u j ∧ u i ≠ v j ∧ v i ≠ u j ∧ v i ≠ v j ∧
    G.adj (u i) (u j) = false ∧ G.adj (u i) (v j) = false ∧
    G.adj (v i) (u j) = false ∧ G.adj (v i) (v j) = false

theorem InducedMatching.u_ne_v {n k : Nat} {G : Graph n}
    (M : InducedMatching G k) (i : Fin k) : M.u i ≠ M.v i :=
  Graph.adj_ne (M.edge i)

def InducedMatching.empty {n : Nat} (G : Graph n) : InducedMatching G 0 where
  u := Fin.elim0
  v := Fin.elim0
  edge i := Fin.elim0 i
  no_cross i := Fin.elim0 i

/-- Indexed vertex list `Fin (2 * k) → Fin n` enumerating all endpoints of `M`. -/
def InducedMatching.vertex {n k : Nat} {G : Graph n}
    (M : InducedMatching G k) (idx : Fin (2 * k)) : Fin n :=
  if idx.val % 2 = 0 then M.u ⟨idx.val / 2, by omega⟩
  else M.v ⟨idx.val / 2, by omega⟩

def InducedMatching.edgeIdx {k : Nat} (idx : Fin (2 * k)) : Fin k :=
  ⟨idx.val / 2, by omega⟩

theorem InducedMatching.vertex_injective {n k : Nat} {G : Graph n}
    (M : InducedMatching G k) : ∀ p q : Fin (2 * k), M.vertex p = M.vertex q → p = q := by
  intro p q hpq
  by_cases hdiv : p.val / 2 = q.val / 2
  · have hmod : p.val % 2 = q.val % 2 := by
      by_cases hp : p.val % 2 = 0 <;> by_cases hq : q.val % 2 = 0
      · omega
      · exfalso
        simp only [InducedMatching.vertex, hp, hq] at hpq
        have hidx : (⟨p.val / 2, by omega⟩ : Fin k) = ⟨q.val / 2, by omega⟩ :=
          Fin.ext hdiv
        rw [hidx] at hpq
        exact M.u_ne_v ⟨q.val / 2, by omega⟩ hpq
      · exfalso
        simp only [InducedMatching.vertex, hp, hq] at hpq
        have hidx : (⟨p.val / 2, by omega⟩ : Fin k) = ⟨q.val / 2, by omega⟩ :=
          Fin.ext hdiv
        rw [hidx] at hpq
        exact (M.u_ne_v ⟨q.val / 2, by omega⟩).symm hpq
      · omega
    exact Fin.ext (by omega)
  · exfalso
    have hne : InducedMatching.edgeIdx p ≠ InducedMatching.edgeIdx q := by
      intro h; apply hdiv; exact congrArg Fin.val h
    have hc := M.no_cross (InducedMatching.edgeIdx p) (InducedMatching.edgeIdx q) hne
    simp only [InducedMatching.vertex, InducedMatching.edgeIdx] at hpq hc
    by_cases hp : p.val % 2 = 0 <;> by_cases hq : q.val % 2 = 0 <;>
      simp only [hp, hq, ↓reduceIte] at hpq
    · exact hc.1 hpq
    · exact hc.2.1 hpq
    · exact hc.2.2.1 hpq
    · exact hc.2.2.2.1 hpq

theorem InducedMatching.no_cross_vertex {n k : Nat} {G : Graph n}
    (M : InducedMatching G k) {p q : Fin (2 * k)}
    (hdiff : InducedMatching.edgeIdx p ≠ InducedMatching.edgeIdx q) :
    G.adj (M.vertex p) (M.vertex q) = false := by
  have hc := M.no_cross (InducedMatching.edgeIdx p) (InducedMatching.edgeIdx q) hdiff
  simp only [InducedMatching.vertex]
  by_cases hp : p.val % 2 = 0 <;> by_cases hq : q.val % 2 = 0 <;>
    simp only [hp, hq, ↓reduceIte]
  · exact hc.2.2.2.2.1
  · exact hc.2.2.2.2.2.1
  · exact hc.2.2.2.2.2.2.1
  · exact hc.2.2.2.2.2.2.2

/--
Every vertex in `V(M)` has a unique neighbor in `V(M)` (namely its matching partner),
confirming that the induced subgraph `<M>` is a disjoint union of `K_2`'s (Example 3.1).
-/
theorem InducedMatching.unique_neighbor_in_VM {n k : Nat} {G : Graph n}
    (M : InducedMatching G k) (p : Fin (2 * k)) :
    ∃ q : Fin (2 * k), G.adj (M.vertex p) (M.vertex q) = true ∧
      ∀ r : Fin (2 * k), G.adj (M.vertex p) (M.vertex r) = true → r = q := by
  have hp_lt := p.isLt
  let q : Fin (2 * k) := if hp0 : p.val % 2 = 0 then ⟨p.val + 1, by omega⟩ else ⟨p.val - 1, by omega⟩
  refine ⟨q, ?_, ?_⟩
  · by_cases hp : p.val % 2 = 0
    · have hq1 : q.val = p.val + 1 := by simp [q, hp]
      have hqmod : q.val % 2 = 1 := by omega
      have hqdiv : q.val / 2 = p.val / 2 := by omega
      simp only [InducedMatching.vertex, hp, hqmod, ↓reduceIte]
      have hidx : (⟨q.val / 2, by omega⟩ : Fin k) = ⟨p.val / 2, by omega⟩ := Fin.ext hqdiv
      rw [hidx]
      exact M.edge ⟨p.val / 2, by omega⟩
    · have hq1 : q.val = p.val - 1 := by simp [q, hp]
      have hqmod : q.val % 2 = 0 := by omega
      have hqdiv : q.val / 2 = p.val / 2 := by omega
      simp only [InducedMatching.vertex, hp, hqmod, ↓reduceIte]
      have hidx : (⟨q.val / 2, by omega⟩ : Fin k) = ⟨p.val / 2, by omega⟩ := Fin.ext hqdiv
      rw [hidx, G.symm]
      exact M.edge ⟨p.val / 2, by omega⟩
  · intro r hr
    have hr_lt := r.isLt
    have hdiv : InducedMatching.edgeIdx p = InducedMatching.edgeIdx r := by
      by_cases h : InducedMatching.edgeIdx p = InducedMatching.edgeIdx r
      · exact h
      · exfalso
        have hf := M.no_cross_vertex h
        rw [hf] at hr
        cases hr
    have hdiv' : p.val / 2 = r.val / 2 := congrArg Fin.val hdiv
    have hne : p ≠ r := by
      intro hpeq
      subst hpeq
      rw [G.loopless] at hr
      cases hr
    have hne' : p.val ≠ r.val := fun h => hne (Fin.ext h)
    apply Fin.ext
    by_cases hp : p.val % 2 = 0
    · have hq1 : q.val = p.val + 1 := by simp [q, hp]
      omega
    · have hq1 : q.val = p.val - 1 := by simp [q, hp]
      omega

/-! ## 3. List Pigeonhole Helpers (Pure `Init`) -/

theorem nodup_map_of_inj {α β : Type} {f : α → β} (hf : ∀ x y, f x = f y → x = y) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    simp only [List.map_cons, List.nodup_cons] at h ⊢
    refine ⟨?_, nodup_map_of_inj hf h.2⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨b, hb, hfb⟩
    exact h.1 (hf b a hfb ▸ hb)

theorem nodup_finRange (m : Nat) : (List.finRange m).Nodup :=
  List.nodup_finRange m

theorem mem_erase_of_ne {α : Type} [DecidableEq α] {x a : α} {l : List α}
    (hx : x ∈ l) (hne : x ≠ a) : x ∈ l.erase a := by
  induction l with
  | nil => cases hx
  | cons b t ih =>
    simp only [List.erase_cons]
    by_cases hba : (b == a) = true
    · simp only [hba]
      have hbeq : b = a := eq_of_beq hba
      rcases List.mem_cons.mp hx with rfl | ht
      · exact absurd hbeq hne
      · exact ht
    · have hbf : (b == a) = false := Bool.eq_false_iff.mpr hba
      simp only [hbf]
      rcases List.mem_cons.mp hx with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem b (ih ht)

theorem length_erase_add_one {α : Type} [DecidableEq α] {a : α} {l : List α}
    (ha : a ∈ l) : (l.erase a).length + 1 = l.length := by
  induction l with
  | nil => cases ha
  | cons b t ih =>
    simp only [List.erase_cons]
    by_cases hba : (b == a) = true
    · simp [hba]
    · have hne : a ≠ b := fun h => hba (beq_iff_eq.mpr h.symm)
      have hbf : (b == a) = false := Bool.eq_false_iff.mpr hba
      simp [hbf]
      rcases List.mem_cons.mp ha with rfl | ht
      · exact absurd rfl hne
      · have := ih ht
        omega

theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {l u : List α}, l.Nodup → (∀ x ∈ l, x ∈ u) → l.length ≤ u.length
  | [], u, _, _ => Nat.zero_le u.length
  | a :: t, u, hnd, hsub => by
    simp only [List.nodup_cons] at hnd
    have ha : a ∈ u := hsub a List.mem_cons_self
    have hsub' : ∀ x ∈ t, x ∈ u.erase a := by
      intro x hx
      have hx_ne : x ≠ a := fun h => hnd.1 (h ▸ hx)
      exact mem_erase_of_ne (hsub x (List.mem_cons_of_mem a hx)) hx_ne
    have ih := nodup_length_le_of_subset hnd.2 hsub'
    have hlen := length_erase_add_one ha
    simp only [List.length_cons]
    omega

theorem nodup_fin_length_le {n : Nat} {l : List (Fin n)} (hnd : l.Nodup) :
    l.length ≤ n := by
  have h := nodup_length_le_of_subset hnd (fun x _ => List.mem_finRange x)
  simpa [List.length_finRange] using h

theorem InducedMatching.two_mul_le {n k : Nat} {G : Graph n}
    (M : InducedMatching G k) : 2 * k ≤ n := by
  let L := (List.finRange (2 * k)).map M.vertex
  have hnd : L.Nodup := nodup_map_of_inj M.vertex_injective (nodup_finRange (2 * k))
  have hle := nodup_fin_length_le hnd
  simpa [L, List.length_map, List.length_finRange] using hle

/-! ## 4. Noncomputable `betaStar` Definition -/

open Classical in
/-- The induced matching number `beta_*(G)` = maximum size of an induced matching in `G`. -/
noncomputable def betaStar {n : Nat} (G : Graph n) : Nat :=
  let rec go : Nat → Nat
    | 0 => 0
    | m + 1 => if Nonempty (InducedMatching G (m + 1)) then m + 1 else go m
  go n

private theorem betaStar_go_spec {n : Nat} (G : Graph n) :
    ∀ b, Nonempty (InducedMatching G (betaStar.go G b))
  | 0 => ⟨InducedMatching.empty G⟩
  | m + 1 => by
    simp only [betaStar.go]
    split
    · assumption
    · exact betaStar_go_spec G m

theorem betaStar_spec {n : Nat} (G : Graph n) :
    Nonempty (InducedMatching G (betaStar G)) :=
  betaStar_go_spec G n

private theorem betaStar_go_le {n : Nat} (G : Graph n) :
    ∀ b {k}, k ≤ b → Nonempty (InducedMatching G k) → k ≤ betaStar.go G b
  | 0, k, hk, _ => by simp only [betaStar.go]; omega
  | m + 1, k, hk, hM => by
    simp only [betaStar.go]
    split
    · exact hk
    · rename_i hno
      have hk' : k ≤ m := by
        rcases Nat.eq_or_lt_of_le hk with rfl | hlt
        · exact absurd hM hno
        · omega
      exact betaStar_go_le G m hk' hM

theorem le_betaStar {n k : Nat} {G : Graph n}
    (M : InducedMatching G k) : k ≤ betaStar G := by
  have h2k : 2 * k ≤ n := M.two_mul_le
  exact betaStar_go_le G n (by omega) ⟨M⟩

theorem betaStar_le_of_forall {n b : Nat} {G : Graph n}
    (h : ∀ {k}, Nonempty (InducedMatching G k) → k ≤ b) :
    betaStar G ≤ b :=
  h (betaStar_spec G)

/-! ## 5. Key Overlap Lemma and Nordhaus-Gaddum Upper Bound -/

/-- Among any 3 distinct indices in `Fin (2 * k)`, one lies in a different matching edge from the other two. -/
private theorem three_indices_pivot {k : Nat} {p q r : Fin (2 * k)}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    (p.val / 2 ≠ q.val / 2 ∧ p.val / 2 ≠ r.val / 2) ∨
    (q.val / 2 ≠ p.val / 2 ∧ q.val / 2 ≠ r.val / 2) ∨
    (r.val / 2 ≠ p.val / 2 ∧ r.val / 2 ≠ q.val / 2) := by
  have hpq' : p.val ≠ q.val := fun h => hpq (Fin.ext h)
  have hpr' : p.val ≠ r.val := fun h => hpr (Fin.ext h)
  have hqr' : q.val ≠ r.val := fun h => hqr (Fin.ext h)
  omega

/--
Core structural lemma: if `M₁` is an induced matching in `G` and `M₂` is an induced
matching in `Ḡ`, their vertex sets intersect in at most 2 vertices.
Equivalently, there do not exist 3 pairwise distinct vertices belonging to both.
-/
theorem no_three_common_vertices {n k₁ k₂ : Nat} {G : Graph n}
    (M₁ : InducedMatching G k₁) (M₂ : InducedMatching (complement G) k₂)
    (x y z : Fin n) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx1 : ∃ p₁, M₁.vertex p₁ = x) (hy1 : ∃ p₁, M₁.vertex p₁ = y) (hz1 : ∃ p₁, M₁.vertex p₁ = z)
    (hx2 : ∃ p₂, M₂.vertex p₂ = x) (hy2 : ∃ p₂, M₂.vertex p₂ = y) (hz2 : ∃ p₂, M₂.vertex p₂ = z) :
    False := by
  -- Helper assuming `z` is the pivot in `M₂` (in a different `M₂`-edge from `x` and `y`)
  have pivot_contra :
      ∀ (a b c : Fin n), a ≠ b → a ≠ c → b ≠ c →
        (∃ pa, M₁.vertex pa = a) → (∃ pb, M₁.vertex pb = b) → (∃ pc, M₁.vertex pc = c) →
        ∀ (qa qb qc : Fin (2 * k₂)),
          M₂.vertex qa = a → M₂.vertex qb = b → M₂.vertex qc = c →
          InducedMatching.edgeIdx qc ≠ InducedMatching.edgeIdx qa →
          InducedMatching.edgeIdx qc ≠ InducedMatching.edgeIdx qb →
          False := by
    intro a b c hab hac hbc ⟨pa, hpa⟩ ⟨pb, hpb⟩ ⟨pc, hpc⟩ qa qb qc hqa hqb hqc hca hcb
    have hcomp_ca : (complement G).adj c a = false := by
      rw [← hqc, ← hqa]; exact M₂.no_cross_vertex hca
    have hcomp_cb : (complement G).adj c b = false := by
      rw [← hqc, ← hqb]; exact M₂.no_cross_vertex hcb
    rw [complement_adj G hbc.symm] at hcomp_cb
    rw [complement_adj G hac.symm] at hcomp_ca
    have hG_ca : G.adj c a = true := by cases h : G.adj c a <;> simp_all
    have hG_cb : G.adj c b = true := by cases h : G.adj c b <;> simp_all
    have he_ca : InducedMatching.edgeIdx pc = InducedMatching.edgeIdx pa := by
      by_cases h : InducedMatching.edgeIdx pc = InducedMatching.edgeIdx pa
      · exact h
      · exfalso
        have hf := M₁.no_cross_vertex h
        rw [hpc, hpa, hG_ca] at hf
        cases hf
    have he_cb : InducedMatching.edgeIdx pc = InducedMatching.edgeIdx pb := by
      by_cases h : InducedMatching.edgeIdx pc = InducedMatching.edgeIdx pb
      · exact h
      · exfalso
        have hf := M₁.no_cross_vertex h
        rw [hpc, hpb, hG_cb] at hf
        cases hf
    have hdiv_ab : pa.val / 2 = pb.val / 2 := by
      have h1 : pc.val / 2 = pa.val / 2 := congrArg Fin.val he_ca
      have h2 : pc.val / 2 = pb.val / 2 := congrArg Fin.val he_cb
      omega
    have hpa_ne_pc : pa ≠ pc := by intro h; apply hac; rw [← hpa, ← hpc, h]
    have hpb_ne_pc : pb ≠ pc := by intro h; apply hbc; rw [← hpb, ← hpc, h]
    have hpa_val : pa.val ≠ pc.val := fun h => hpa_ne_pc (Fin.ext h)
    have hpb_val : pb.val ≠ pc.val := fun h => hpb_ne_pc (Fin.ext h)
    have h1 : pc.val / 2 = pa.val / 2 := congrArg Fin.val he_ca
    have h2 : pc.val / 2 = pb.val / 2 := congrArg Fin.val he_cb
    have hpab : pa = pb := Fin.ext (by omega)
    apply hab
    rw [← hpa, ← hpb, hpab]
  rcases hx2 with ⟨qx, hqx⟩
  rcases hy2 with ⟨qy, hqy⟩
  rcases hz2 with ⟨qz, hqz⟩
  have hqxy : qx ≠ qy := fun h => hxy (by rw [← hqx, ← hqy, h])
  have hqxz : qx ≠ qz := fun h => hxz (by rw [← hqx, ← hqz, h])
  have hqyz : qy ≠ qz := fun h => hyz (by rw [← hqy, ← hqz, h])
  rcases three_indices_pivot hqxy hqxz hqyz with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact pivot_contra y z x hyz hxy.symm hxz.symm hy1 hz1 hx1 qy qz qx hqy hqz hqx
      (fun h => h1 (congrArg Fin.val h)) (fun h => h2 (congrArg Fin.val h))
  · exact pivot_contra x z y hxz hxy hyz.symm hx1 hz1 hy1 qx qz qy hqx hqz hqy
      (fun h => h1 (congrArg Fin.val h)) (fun h => h2 (congrArg Fin.val h))
  · exact pivot_contra x y z hxy hxz hyz hx1 hy1 hz1 qx qy qz hqx hqy hqz
      (fun h => h1 (congrArg Fin.val h)) (fun h => h2 (congrArg Fin.val h))

private theorem list_filter_length_add {α : Type} (p : α → Bool) :
    ∀ (l : List α), (l.filter p).length + (l.filter (fun x => !(p x))).length = l.length
  | [] => by simp
  | a :: t => by
    have ih := list_filter_length_add p t
    cases hp : p a <;> simp [hp] <;> omega

private theorem nodup_filter {α : Type} (p : α → Bool) :
    ∀ {l : List α}, l.Nodup → (l.filter p).Nodup
  | [], _ => List.nodup_nil
  | a :: t, h => by
    simp only [List.nodup_cons] at h
    have ih := nodup_filter p h.2
    by_cases hp : p a = true
    · simp only [List.filter_cons, hp, ↓reduceIte, List.nodup_cons]
      refine ⟨?_, ih⟩
      intro hmem
      exact h.1 (List.mem_filter.mp hmem).1
    · have hpf : p a = false := Bool.eq_false_iff.mpr hp
      simp only [List.filter_cons, hpf]
      exact ih

private theorem nodup_append_of_disjoint {α : Type} :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → l₂.Nodup → (∀ x ∈ l₁, x ∉ l₂) → (l₁ ++ l₂).Nodup
  | [], l₂, _, h2, _ => by simpa using h2
  | a :: t, l₂, h1, h2, hdisj => by
    simp only [List.nodup_cons, List.cons_append] at h1 ⊢
    refine ⟨?_, nodup_append_of_disjoint h1.2 h2 (fun x hx => hdisj x (List.mem_cons_of_mem a hx))⟩
    intro hmem
    rcases List.mem_append.mp hmem with ht | hl2
    · exact h1.1 ht
    · exact hdisj a List.mem_cons_self hl2

theorem inducedMatching_pair_bound {n k₁ k₂ : Nat} {G : Graph n}
    (M₁ : InducedMatching G k₁) (M₂ : InducedMatching (complement G) k₂) :
    2 * k₁ + 2 * k₂ ≤ n + 2 := by
  let L₁ : List (Fin n) := (List.finRange (2 * k₁)).map M₁.vertex
  let L₂ : List (Fin n) := (List.finRange (2 * k₂)).map M₂.vertex
  have hnd1 : L₁.Nodup := nodup_map_of_inj M₁.vertex_injective (nodup_finRange (2 * k₁))
  have hnd2 : L₂.Nodup := nodup_map_of_inj M₂.vertex_injective (nodup_finRange (2 * k₂))
  let p : Fin n → Bool := fun v => decide (v ∈ L₁)
  let L₁₂ := L₂.filter p
  let L₂' := L₂.filter (fun v => !(p v))
  have hsplit : L₁₂.length + L₂'.length = L₂.length := list_filter_length_add p L₂
  have hnd_u : (L₁ ++ L₂').Nodup := by
    refine nodup_append_of_disjoint hnd1 (nodup_filter _ hnd2) ?_
    intro x hx hmem
    have hf := List.mem_filter.mp hmem
    have hpx : p x = true := decide_eq_true hx
    rw [hpx] at hf
    simp at hf
  have hle_n : (L₁ ++ L₂').length ≤ n := nodup_fin_length_le hnd_u
  have hle_2 : L₁₂.length ≤ 2 := by
    have hnd12 : L₁₂.Nodup := nodup_filter p hnd2
    match hm : L₁₂ with
    | [] => simp
    | [_] => simp
    | [_, _] => simp
    | x :: y :: z :: rest =>
      exfalso
      have hnd12' : (x :: y :: z :: rest).Nodup := hm ▸ hnd12
      simp only [List.nodup_cons, List.mem_cons, not_or] at hnd12'
      have hxy : x ≠ y := hnd12'.1.1
      have hxz : x ≠ z := hnd12'.1.2.1
      have hyz : y ≠ z := hnd12'.2.1.1
      have hx_in : x ∈ L₁₂ := by rw [hm]; exact List.mem_cons_self
      have hy_in : y ∈ L₁₂ := by rw [hm]; exact List.mem_cons_of_mem x List.mem_cons_self
      have hz_in : z ∈ L₁₂ := by rw [hm]; exact List.mem_cons_of_mem x (List.mem_cons_of_mem y List.mem_cons_self)
      have hx12 := List.mem_filter.mp hx_in
      have hy12 := List.mem_filter.mp hy_in
      have hz12 := List.mem_filter.mp hz_in
      have hx1 : x ∈ L₁ := of_decide_eq_true hx12.2
      have hy1 : y ∈ L₁ := of_decide_eq_true hy12.2
      have hz1 : z ∈ L₁ := of_decide_eq_true hz12.2
      rcases List.mem_map.mp hx1 with ⟨px1, _, hpx1⟩
      rcases List.mem_map.mp hy1 with ⟨py1, _, hpy1⟩
      rcases List.mem_map.mp hz1 with ⟨pz1, _, hpz1⟩
      rcases List.mem_map.mp hx12.1 with ⟨px2, _, hpx2⟩
      rcases List.mem_map.mp hy12.1 with ⟨py2, _, hpy2⟩
      rcases List.mem_map.mp hz12.1 with ⟨pz2, _, hpz2⟩
      exact no_three_common_vertices M₁ M₂ x y z hxy hxz hyz
        ⟨px1, hpx1⟩ ⟨py1, hpy1⟩ ⟨pz1, hpz1⟩ ⟨px2, hpx2⟩ ⟨py2, hpy2⟩ ⟨pz2, hpz2⟩
  have hlen1 : L₁.length = 2 * k₁ := by simp [L₁]
  have hlen2 : L₂.length = 2 * k₂ := by simp [L₂]
  rw [List.length_append] at hle_n
  omega

/-- **Upper Sum Bound:** For every graph `G` on `n` vertices, `beta_*(G) + beta_*(Ḡ) ≤ n / 2 + 1`. -/
theorem nordhaus_gaddum_sum_upper {n : Nat} (G : Graph n) :
    betaStar G + betaStar (complement G) ≤ n / 2 + 1 := by
  rcases betaStar_spec G with ⟨M₁⟩
  rcases betaStar_spec (complement G) with ⟨M₂⟩
  have h := inducedMatching_pair_bound M₁ M₂
  omega

/-- **Upper Product Bound:** For every graph `G` on `n` vertices, `beta_*(G) * beta_*(Ḡ) ≤ (n / 2 + 1)^2 / 4`. -/
theorem nordhaus_gaddum_prod_upper {n : Nat} (G : Graph n) :
    betaStar G * betaStar (complement G) ≤ (n / 2 + 1) * (n / 2 + 1) / 4 := by
  have hsum := nordhaus_gaddum_sum_upper G
  let a := betaStar G
  let b := betaStar (complement G)
  let S := n / 2 + 1
  change a * b ≤ S * S / 4
  have hsum' : a + b ≤ S := hsum
  have h4ab : 4 * (a * b) ≤ (a + b) * (a + b) := by
    have step : ∀ x d : Nat, 4 * (x * (x + d)) ≤ (x + (x + d)) * (x + (x + d)) := by
      intro x d
      have hl : 4 * (x * (x + d)) = 4 * (x * x) + 4 * (x * d) := by
        simp only [Nat.mul_add]
      have hr : (x + (x + d)) * (x + (x + d)) = 4 * (x * x) + 4 * (x * d) + d * d := by
        have h1 : x + (x + d) = 2 * x + d := by omega
        rw [h1]
        simp only [Nat.mul_add, Nat.add_mul]
        have h2x : (2 * x) * d = 2 * (x * d) := Nat.mul_assoc 2 x d
        have hdx : d * (2 * x) = 2 * (x * d) := by
          rw [Nat.mul_comm d (2 * x), Nat.mul_assoc 2 x d]
        have h2x2 : (2 * x) * (2 * x) = 4 * (x * x) := by
          rw [Nat.mul_assoc 2 x (2 * x), ← Nat.mul_assoc x 2 x, Nat.mul_comm x 2,
              Nat.mul_assoc 2 x x, ← Nat.mul_assoc 2 2 (x * x)]
        omega
      rw [hl, hr]
      exact Nat.le_add_right _ _
    rcases Nat.le_total a b with hab | hba
    · have hb : b = a + (b - a) := (Nat.add_sub_of_le hab).symm
      rw [hb]
      exact step a (b - a)
    · have ha : a = b + (a - b) := (Nat.add_sub_of_le hba).symm
      rw [ha, Nat.mul_comm (b + (a - b)) b, Nat.add_comm (b + (a - b)) b]
      exact step b (a - b)
  have hsq : (a + b) * (a + b) ≤ S * S := Nat.mul_le_mul hsum' hsum'
  have h4 : 4 * (a * b) ≤ S * S := Nat.le_trans h4ab hsq
  exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)

/-! ## 6. Lower Bounds and Boundary Cases (`n = 0, 1, 2`) -/

/-- Exact value for `n = 0`: `beta_*(G) = 0`. -/
theorem betaStar_n0 (G : Graph 0) : betaStar G = 0 := by
  apply Nat.eq_zero_of_le_zero
  rcases betaStar_spec G with ⟨M⟩
  have h := M.two_mul_le
  omega

/-- Exact value for `n = 1`: `beta_*(G) = 0`. -/
theorem betaStar_n1 (G : Graph 1) : betaStar G = 0 := by
  apply Nat.eq_zero_of_le_zero
  rcases betaStar_spec G with ⟨M⟩
  have h := M.two_mul_le
  omega

/-- Single-edge induced matching constructor. -/
def singleEdgeMatching {n : Nat} {G : Graph n} {x y : Fin n}
    (h : G.adj x y = true) : InducedMatching G 1 where
  u _ := x
  v _ := y
  edge _ := h
  no_cross i j hij := by
    exfalso; apply hij; exact Fin.ext (by omega)

/-- **Lower Sum Bound** for `n ≥ 2`: `1 ≤ beta_*(G) + beta_*(Ḡ)`. -/
theorem nordhaus_gaddum_sum_lower {n : Nat} (hn : 2 ≤ n) (G : Graph n) :
    1 ≤ betaStar G + betaStar (complement G) := by
  let x : Fin n := ⟨0, by omega⟩
  let y : Fin n := ⟨1, by omega⟩
  have hne : x ≠ y := by intro h; have := congrArg Fin.val h; simp [x, y] at this
  by_cases hadj : G.adj x y = true
  · have h1 : 1 ≤ betaStar G := le_betaStar (singleEdgeMatching hadj)
    omega
  · have hf : G.adj x y = false := Bool.eq_false_iff.mpr hadj
    have hcomp : (complement G).adj x y = true := by
      rw [complement_adj G hne, hf]; rfl
    have h2 : 1 ≤ betaStar (complement G) := le_betaStar (singleEdgeMatching hcomp)
    omega

/-- Exact value for `n = 2`: `beta_*(G) + beta_*(Ḡ) = 1` and `beta_*(G) * beta_*(Ḡ) = 0`. -/
theorem nordhaus_gaddum_n2 (G : Graph 2) :
    betaStar G + betaStar (complement G) = 1 ∧ betaStar G * betaStar (complement G) = 0 := by
  have hsum_lo : 1 ≤ betaStar G + betaStar (complement G) := nordhaus_gaddum_sum_lower (by omega) G
  have h1 : betaStar G ≤ 1 := by
    rcases betaStar_spec G with ⟨M⟩; have := M.two_mul_le; omega
  have h2 : betaStar (complement G) ≤ 1 := by
    rcases betaStar_spec (complement G) with ⟨M⟩; have := M.two_mul_le; omega
  -- Either edge (0,1) is in G or in complement G, and cannot have both ≥ 1:
  let x : Fin 2 := ⟨0, by omega⟩
  let y : Fin 2 := ⟨1, by omega⟩
  have no_both : ∀ (H : Graph 2),
      betaStar H ≥ 1 → betaStar (complement H) ≥ 1 → False := by
    intro H hA hB
    rcases betaStar_spec H with ⟨MA⟩
    rcases betaStar_spec (complement H) with ⟨MB⟩
    have ha1 : MA.u ⟨0, by omega⟩ ≠ MA.v ⟨0, by omega⟩ := MA.u_ne_v ⟨0, by omega⟩
    have hb1 : MB.u ⟨0, by omega⟩ ≠ MB.v ⟨0, by omega⟩ := MB.u_ne_v ⟨0, by omega⟩
    have ea := MA.edge ⟨0, by omega⟩
    have eb := MB.edge ⟨0, by omega⟩
    -- In Fin 2, any two distinct vertices are {0, 1}
    have hfin2 : ∀ (p q : Fin 2), p ≠ q → (p = x ∧ q = y) ∨ (p = y ∧ q = x) := by
      intro p q hpq; rcases p with ⟨pv, hpv⟩; rcases q with ⟨qv, hqv⟩
      have : pv ≠ qv := fun h => hpq (Fin.ext h)
      rcases (by omega : (pv = 0 ∧ qv = 1) ∨ (pv = 1 ∧ qv = 0)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; exact ⟨rfl, rfl⟩
      · right; exact ⟨rfl, rfl⟩
    rcases hfin2 _ _ ha1 with ⟨hux, huy⟩ | ⟨huy, hux⟩ <;>
      rcases hfin2 _ _ hb1 with ⟨hvx, hvy⟩ | ⟨hvy, hvx⟩
    · rw [hux, huy] at ea; rw [hvx, hvy] at eb
      rw [complement_adj_iff] at eb; rw [ea] at eb; exact Bool.false_ne_true eb.2.symm
    · rw [hux, huy] at ea; rw [hvy, hvx] at eb
      rw [complement_adj_iff] at eb; rw [H.symm, ea] at eb; exact Bool.false_ne_true eb.2.symm
    · rw [huy, hux] at ea; rw [hvx, hvy] at eb
      rw [complement_adj_iff] at eb; rw [H.symm, ea] at eb; exact Bool.false_ne_true eb.2.symm
    · rw [huy, hux] at ea; rw [hvy, hvx] at eb
      rw [complement_adj_iff] at eb; rw [ea] at eb; exact Bool.false_ne_true eb.2.symm
  have hprod : betaStar G * betaStar (complement G) = 0 := by
    by_cases ha : betaStar G = 0
    · simp [ha]
    · by_cases hb : betaStar (complement G) = 0
      · simp [hb]
      · exfalso; exact no_both G (by omega) (by omega)
  have hsum : betaStar G + betaStar (complement G) = 1 := by
    by_cases ha : betaStar G = 0
    · omega
    · have : betaStar (complement G) = 0 := by
        by_cases hb : betaStar (complement G) = 0
        · exact hb
        · exfalso; exact no_both G (by omega) (by omega)
      omega
  exact ⟨hsum, hprod⟩

/-! ## 7. Sharpness Witnesses for All Bounds -/

/-- For `K_n`, `beta_*(K̄_n) = 0`, and for `n ≥ 2`, `beta_*(K_n) = 1`. -/
theorem betaStar_complement_complete (n : Nat) :
    betaStar (complement (completeGraph n)) = 0 := by
  apply Nat.eq_zero_of_le_zero
  rcases betaStar_spec (complement (completeGraph n)) with ⟨M⟩
  by_cases hk : betaStar (complement (completeGraph n)) = 0
  · exact Nat.le_of_eq hk
  · exfalso
    have hpos : 0 < betaStar (complement (completeGraph n)) := Nat.pos_of_ne_zero hk
    have he := M.edge ⟨0, hpos⟩
    have hne := M.u_ne_v ⟨0, hpos⟩
    rw [complement_adj (completeGraph n) hne] at he
    simp [completeGraph] at he
    exact hne he

theorem betaStar_complete_le_one (n : Nat) :
    betaStar (completeGraph n) ≤ 1 := by
  rcases betaStar_spec (completeGraph n) with ⟨M⟩
  by_cases h2 : 2 ≤ betaStar (completeGraph n)
  · exfalso
    have hc := M.no_cross ⟨0, by omega⟩ ⟨1, by omega⟩ (by intro h; have := congrArg Fin.val h; simp at this)
    have hu01 : M.u ⟨0, by omega⟩ ≠ M.u ⟨1, by omega⟩ := hc.1
    have hadj : (completeGraph n).adj (M.u ⟨0, by omega⟩) (M.u ⟨1, by omega⟩) = false := hc.2.2.2.2.1
    simp [completeGraph] at hadj
    exact hu01 hadj
  · omega

theorem betaStar_complete_n_ge_2 {n : Nat} (hn : 2 ≤ n) :
    betaStar (completeGraph n) = 1 := by
  have hle := betaStar_complete_le_one n
  let x : Fin n := ⟨0, by omega⟩
  let y : Fin n := ⟨1, by omega⟩
  have hne : x ≠ y := by intro h; have := congrArg Fin.val h; simp [x, y] at this
  have hadj : (completeGraph n).adj x y = true := by
    simp [completeGraph, beq_false_of_ne hne]
  have hge : 1 ≤ betaStar (completeGraph n) := le_betaStar (singleEdgeMatching hadj)
  omega

/--
**Lower Bounds Sharpness** (`n ≥ 2`): `G = K_n` achieves `beta_*(G) + beta_*(Ḡ) = 1`
and `beta_*(G) * beta_*(Ḡ) = 0`.
-/
theorem nordhaus_gaddum_lower_sharp {n : Nat} (hn : 2 ≤ n) :
    ∃ G : Graph n, betaStar G + betaStar (complement G) = 1 ∧
      betaStar G * betaStar (complement G) = 0 := by
  refine ⟨completeGraph n, ?_, ?_⟩
  · rw [betaStar_complete_n_ge_2 hn, betaStar_complement_complete n]
  · rw [betaStar_complete_n_ge_2 hn, betaStar_complement_complete n]

/--
Witness 1 (`b = 1`): `a` disjoint `K_2`'s (`0-1, 2-3, ..., (2a-2)-(2a-1)`) plus `n - 2a` isolates.
-/
def witnessDisjointEdges (n a : Nat) : Graph n where
  adj x y := decide (x.val < 2 * a ∧ y.val < 2 * a ∧ x.val / 2 = y.val / 2 ∧ x.val ≠ y.val)
  symm x y := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor <;> intro ⟨h1, h2, h3, h4⟩ <;> exact ⟨h2, h1, h3.symm, h4.symm⟩
  loopless x := by simp

theorem witnessDisjointEdges_exact {n : Nat} (hn : 3 ≤ n) :
    betaStar (witnessDisjointEdges n (n / 2)) = n / 2 ∧
    betaStar (complement (witnessDisjointEdges n (n / 2))) = 1 := by
  let a := n / 2
  let G := witnessDisjointEdges n a
  change betaStar G = a ∧ betaStar (complement G) = 1
  have ha : 1 ≤ a := by omega
  have h2a : 2 * a ≤ n := by omega
  let M₁ : InducedMatching G a :=
    { u := fun i => ⟨2 * i.val, by have := i.isLt; omega⟩
      v := fun i => ⟨2 * i.val + 1, by have := i.isLt; omega⟩
      edge := fun i => by
        have hi := i.isLt
        simp only [G, witnessDisjointEdges, decide_eq_true_eq]
        refine ⟨by omega, by omega, by omega, by omega⟩
      no_cross := fun i j hij => by
        have hi := i.isLt
        have hj := j.isLt
        have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
        simp only [G, witnessDisjointEdges, decide_eq_false_iff_not]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro h; apply hij'; have h' := congrArg Fin.val h; dsimp at h'; omega
        · intro h; have h' := congrArg Fin.val h; dsimp at h'; omega
        · intro h; have h' := congrArg Fin.val h; dsimp at h'; omega
        · intro h; have h' := congrArg Fin.val h; dsimp at h'; omega
        · intro ⟨_, _, h, _⟩; omega
        · intro ⟨_, _, h, _⟩; omega
        · intro ⟨_, _, h, _⟩; omega
        · intro ⟨_, _, h, _⟩; omega }
  have hb1 : a ≤ betaStar G := le_betaStar M₁
  let x : Fin n := ⟨0, by omega⟩
  let z : Fin n := ⟨2, by omega⟩
  have hxz : x ≠ z := by intro h; have := congrArg Fin.val h; simp [x, z] at this
  have hcomp_adj : (complement G).adj x z = true := by
    rw [complement_adj G hxz]
    simp only [G, witnessDisjointEdges, x, z]
    simp
  have hb2 : 1 ≤ betaStar (complement G) := le_betaStar (singleEdgeMatching hcomp_adj)
  have hsum := nordhaus_gaddum_sum_upper G
  exact ⟨by omega, by omega⟩

/--
Witness 2 (`a ≥ 1, b ≥ 2`, `2 * (a + b - 1) ≤ n`):
Vertices `{0, 1} ∪ {2, ..., 2a-1} ∪ {2a, ..., 2a+2b-3}`:
- `G` has `M₁ = {(0,1)} ∪ {(2+2i, 3+2i) : 0 ≤ i < a-1}` and all pairs inside
  `V₂ = {0,1} ∪ {2a, ..., 2a+2b-3}` EXCEPT `M₂ = {(0, 2a), (1, 2a+1)} ∪ {(2a+2j, 2a+2j+1) : 1 ≤ j < b-1}`.
- Then `M₁` is an induced matching of size `a` in `G` and `M₂` is an induced matching of size `b` in `Ḡ`.
-/
def inV2 (a b x : Nat) : Bool :=
  (x < 2) || (2 * a ≤ x && x < 2 * a + 2 * b - 2)

def isM2Edge (a b x y : Nat) : Bool :=
  (x == 0 && y == 2 * a) || (x == 2 * a && y == 0) ||
  (x == 1 && y == 2 * a + 1) || (x == 2 * a + 1 && y == 1) ||
  (2 * a + 2 ≤ x && x < 2 * a + 2 * b - 2 &&
   2 * a + 2 ≤ y && y < 2 * a + 2 * b - 2 &&
   x / 2 == y / 2 && x != y)

def isM1Rest (a x y : Nat) : Bool :=
  2 ≤ x && x < 2 * a && 2 ≤ y && y < 2 * a && x / 2 == y / 2 && x != y

theorem isM2Edge_symm (a b x y : Nat) : isM2Edge a b x y = isM2Edge a b y x := by
  have helper : ∀ p q : Nat, isM2Edge a b p q = true → isM2Edge a b q p = true := by
    intro p q h
    simp only [isM2Edge, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
      decide_eq_true_eq] at h ⊢
    rcases h with (((⟨hp, hq⟩ | ⟨hp, hq⟩) | ⟨hp, hq⟩) | ⟨hp, hq⟩) |
        ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    · left; left; left; right; exact ⟨hq, hp⟩
    · left; left; left; left; exact ⟨hq, hp⟩
    · left; right; exact ⟨hq, hp⟩
    · left; left; right; exact ⟨hq, hp⟩
    · right; exact ⟨⟨⟨⟨⟨h3, h4⟩, h1⟩, h2⟩, h5.symm⟩, h6.symm⟩
  exact Bool.eq_iff_iff.mpr ⟨helper x y, helper y x⟩

theorem isM1Rest_symm (a x y : Nat) : isM1Rest a x y = isM1Rest a y x := by
  have helper : ∀ p q : Nat, isM1Rest a p q = true → isM1Rest a q p = true := by
    intro p q h
    simp only [isM1Rest, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at h ⊢
    rcases h with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    exact ⟨⟨⟨⟨⟨h3, h4⟩, h1⟩, h2⟩, h5.symm⟩, h6.symm⟩
  exact Bool.eq_iff_iff.mpr ⟨helper x y, helper y x⟩

def witnessSplit (n a b : Nat) : Graph n where
  adj x y := (x != y) && (isM1Rest a x.val y.val ||
    (inV2 a b x.val && inV2 a b y.val && !(isM2Edge a b x.val y.val)))
  symm x y := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne]
    rw [isM1Rest_symm, isM2Edge_symm]
    constructor <;> intro ⟨hne, h⟩
    · refine ⟨hne.symm, ?_⟩
      rcases h with h1 | ⟨⟨h2, h3⟩, h4⟩
      · exact Or.inl h1
      · exact Or.inr ⟨⟨h3, h2⟩, h4⟩
    · refine ⟨hne.symm, ?_⟩
      rcases h with h1 | ⟨⟨h2, h3⟩, h4⟩
      · exact Or.inl h1
      · exact Or.inr ⟨⟨h3, h2⟩, h4⟩
  loopless x := by simp

theorem witnessSplit_exact {n a b : Nat} (ha : 1 ≤ a) (hb : 2 ≤ b)
    (hab : 2 * (a + b - 1) ≤ n) (heq : n / 2 + 1 ≤ a + b) :
    betaStar (witnessSplit n a b) = a ∧
    betaStar (complement (witnessSplit n a b)) = b := by
  have hnab : 2 * a + 2 * b - 2 ≤ n := by
    have h1 : a + b - 1 + 1 = a + b := by omega
    have h2 : 2 * (a + b - 1) + 2 = 2 * (a + b - 1 + 1) := by simp [Nat.mul_add]
    rw [h1] at h2
    omega
  let G := witnessSplit n a b
  change betaStar G = a ∧ betaStar (complement G) = b
  -- Build M₁ of size a in G
  let M₁ : InducedMatching G a :=
    { u := fun i => ⟨2 * i.val, by have := i.isLt; omega⟩
      v := fun i => ⟨2 * i.val + 1, by have := i.isLt; omega⟩
      edge := fun i => by
        have hi_lt := i.isLt
        simp only [G, witnessSplit, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne]
        refine ⟨by intro h; have h' := congrArg Fin.val h; dsimp at h'; omega, ?_⟩
        by_cases hi : i.val = 0
        · right
          simp only [hi, Nat.mul_zero, Nat.zero_add, Bool.not_eq_true']
          refine ⟨⟨by simp [inV2], by simp [inV2]⟩, ?_⟩
          have h1 : (0 == 2 * a) = false := beq_false_of_ne (by omega)
          have h2 : (1 == 2 * a) = false := beq_false_of_ne (by omega)
          have h3 : (1 == 2 * a + 1) = false := beq_false_of_ne (by omega)
          have h4 : (0 == 2 * a + 1) = false := beq_false_of_ne (by omega)
          simp [isM2Edge, h1, h2, h3, h4]
        · left
          simp only [isM1Rest, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq]
          omega
      no_cross := fun i j hij => by
        have hi_lt := i.isLt
        have hj_lt := j.isLt
        have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
        have huv : ∀ (p q : Nat) (hp : p < 2 * a) (hq : q < 2 * a),
            p / 2 ≠ q / 2 → G.adj ⟨p, by omega⟩ ⟨q, by omega⟩ = false := by
          intro p q hp hq hpq
          simp only [G, witnessSplit, Bool.and_eq_false_iff, Bool.or_eq_false_iff]
          right
          refine ⟨?_, ?_⟩
          · simp only [isM1Rest, Bool.and_eq_false_iff,
              beq_eq_false_iff_ne, decide_eq_false_iff_not]
            by_cases h1 : 2 ≤ p <;> by_cases h2 : 2 ≤ q <;> simp [h1, h2, hp, hq, hpq]
          · by_cases hp2 : p < 2
            · have hq2 : 2 ≤ q := by omega
              have hinv : inV2 a b q = false := by
                simp only [inV2, Bool.or_eq_false_iff, decide_eq_false_iff_not,
                  Bool.and_eq_false_iff]
                exact ⟨by omega, Or.inl (by omega)⟩
              left; right; exact hinv
            · have hinv : inV2 a b p = false := by
                simp only [inV2, Bool.or_eq_false_iff, decide_eq_false_iff_not,
                  Bool.and_eq_false_iff]
                exact ⟨by omega, Or.inl (by omega)⟩
              left; left; exact hinv
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro h; have h' := congrArg Fin.val h; dsimp at h'; omega
        · intro h; have h' := congrArg Fin.val h; dsimp at h'; omega
        · intro h; have h' := congrArg Fin.val h; dsimp at h'; omega
        · intro h; have h' := congrArg Fin.val h; dsimp at h'; omega
        · exact huv (2 * i.val) (2 * j.val) (by omega) (by omega) (by omega)
        · exact huv (2 * i.val) (2 * j.val + 1) (by omega) (by omega) (by omega)
        · exact huv (2 * i.val + 1) (2 * j.val) (by omega) (by omega) (by omega)
        · exact huv (2 * i.val + 1) (2 * j.val + 1) (by omega) (by omega) (by omega) }
  -- Build M₂ of size b in complement G
  let u2 : Fin b → Nat := fun j =>
    if j.val = 0 then 0 else if j.val = 1 then 1 else 2 * a + 2 * (j.val - 1)
  let v2 : Fin b → Nat := fun j =>
    if j.val = 0 then 2 * a else if j.val = 1 then 2 * a + 1 else 2 * a + 2 * (j.val - 1) + 1
  have hu2_lt : ∀ j : Fin b, u2 j < n := fun j => by
    have hj := j.isLt
    simp only [u2]
    split
    · omega
    · split <;> omega
  have hv2_lt : ∀ j : Fin b, v2 j < n := fun j => by
    have hj := j.isLt
    simp only [v2]
    split
    · omega
    · split <;> omega
  have hu2_V2 : ∀ j : Fin b, inV2 a b (u2 j) = true := fun j => by
    have hj := j.isLt
    simp only [u2, inV2, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    split
    · left; omega
    · split
      · left; omega
      · right; omega
  have hv2_V2 : ∀ j : Fin b, inV2 a b (v2 j) = true := fun j => by
    have hj := j.isLt
    simp only [v2, inV2, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    split
    · right; omega
    · split
      · right; omega
      · right; omega
  have hu2_not_M1 : ∀ j : Fin b, ¬(2 ≤ u2 j ∧ u2 j < 2 * a) := fun j => by
    have hj := j.isLt
    simp only [u2]
    split
    · omega
    · split <;> omega
  have hv2_not_M1 : ∀ j : Fin b, ¬(2 ≤ v2 j ∧ v2 j < 2 * a) := fun j => by
    have hj := j.isLt
    simp only [v2]
    split
    · omega
    · split <;> omega
  have hM2_edge_true : ∀ j : Fin b, isM2Edge a b (u2 j) (v2 j) = true := fun j => by
    have hj := j.isLt
    simp only [u2, v2, isM2Edge, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq]
    by_cases hj0 : j.val = 0
    · simp [hj0]
    · by_cases hj1 : j.val = 1
      · simp [hj1]
      · simp only [hj0, hj1, ↓reduceIte]
        right
        omega
  have hM2_disjoint : ∀ i j : Fin b, i ≠ j →
      u2 i ≠ u2 j ∧ u2 i ≠ v2 j ∧ v2 i ≠ u2 j ∧ v2 i ≠ v2 j := by
    intro i j hij
    have hi := i.isLt
    have hj := j.isLt
    have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
    simp only [u2, v2]
    by_cases hi0 : i.val = 0 <;> by_cases hi1 : i.val = 1 <;>
      by_cases hj0 : j.val = 0 <;> by_cases hj1 : j.val = 1 <;>
      simp [hi0, hi1, hj0, hj1] <;> omega
  have hM2_cross_false : ∀ x y : Nat,
      (x = 0 ∨ x = 1 ∨ (2 * a ≤ x ∧ x < 2 * a + 2 * b - 2)) →
      (y = 0 ∨ y = 1 ∨ (2 * a ≤ y ∧ y < 2 * a + 2 * b - 2)) →
      x ≠ y →
      (∀ (hx : x < n) (hy : y < n),
        isM2Edge a b x y = false → (complement G).adj ⟨x, hx⟩ ⟨y, hy⟩ = false) := by
    intro x y hxV hyV hne hx hy hm2
    rw [complement_adj G (by intro h; apply hne; exact congrArg Fin.val h)]
    simp only [G, witnessSplit, Bool.not_eq_false', Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne]
    refine ⟨fun h => hne (congrArg Fin.val h), ?_⟩
    right
    simp only [Bool.not_eq_true', hm2, and_true]
    have hx2 : inV2 a b x = true := by
      simp only [inV2, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      rcases hxV with rfl | rfl | ⟨h1, h2⟩
      · left; omega
      · left; omega
      · right; omega
    have hy2 : inV2 a b y = true := by
      simp only [inV2, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      rcases hyV with rfl | rfl | ⟨h1, h2⟩
      · left; omega
      · left; omega
      · right; omega
    exact ⟨hx2, hy2⟩
  have hu2_mem : ∀ j : Fin b, u2 j = 0 ∨ u2 j = 1 ∨ (2 * a ≤ u2 j ∧ u2 j < 2 * a + 2 * b - 2) := by
    intro j; have hj := j.isLt; simp only [u2]
    split
    · left; omega
    · split
      · right; left; omega
      · right; right; omega
  have hv2_mem : ∀ j : Fin b, v2 j = 0 ∨ v2 j = 1 ∨ (2 * a ≤ v2 j ∧ v2 j < 2 * a + 2 * b - 2) := by
    intro j; have hj := j.isLt; simp only [v2]
    split
    · right; right; omega
    · split
      · right; right; omega
      · right; right; omega
  have hM2_nonedge_cross : ∀ i j : Fin b, i ≠ j →
      isM2Edge a b (u2 i) (u2 j) = false ∧
      isM2Edge a b (u2 i) (v2 j) = false ∧
      isM2Edge a b (v2 i) (u2 j) = false ∧
      isM2Edge a b (v2 i) (v2 j) = false := by
    intro i j hij
    have hi := i.isLt
    have hj := j.isLt
    have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · apply Bool.eq_false_iff.mpr
      simp only [u2, v2, isM2Edge]
      by_cases hi0 : i.val = 0 <;> by_cases hi1 : i.val = 1 <;>
        by_cases hj0 : j.val = 0 <;> by_cases hj1 : j.val = 1 <;>
        simp [hi0, hi1, hj0, hj1] <;> omega
  let M₂ : InducedMatching (complement G) b :=
    { u := fun j => ⟨u2 j, hu2_lt j⟩
      v := fun j => ⟨v2 j, hv2_lt j⟩
      edge := fun j => by
        have hj := j.isLt
        have hne_val : u2 j ≠ v2 j := by
          simp only [u2, v2]
          split
          · omega
          · split <;> omega
        have hne : (⟨u2 j, hu2_lt j⟩ : Fin n) ≠ ⟨v2 j, hv2_lt j⟩ :=
          fun h => hne_val (congrArg Fin.val h)
        rw [complement_adj G hne]
        simp only [G, witnessSplit, Bool.not_eq_true', Bool.and_eq_false_iff]
        right
        simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff,
          Bool.not_eq_false', hM2_edge_true j]
        refine ⟨?_, Or.inr trivial⟩
        apply Bool.eq_false_iff.mpr
        dsimp
        simp only [isM1Rest, Bool.and_eq_true, decide_eq_true_eq]
        have := hu2_not_M1 j
        omega
      no_cross := fun i j hij => by
        have hd := hM2_disjoint i j hij
        have hc := hM2_nonedge_cross i j hij
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro h; exact hd.1 (congrArg Fin.val h)
        · intro h; exact hd.2.1 (congrArg Fin.val h)
        · intro h; exact hd.2.2.1 (congrArg Fin.val h)
        · intro h; exact hd.2.2.2 (congrArg Fin.val h)
        · exact hM2_cross_false _ _ (hu2_mem i) (hu2_mem j) hd.1 (hu2_lt i) (hu2_lt j) hc.1
        · exact hM2_cross_false _ _ (hu2_mem i) (hv2_mem j) hd.2.1 (hu2_lt i) (hv2_lt j) hc.2.1
        · exact hM2_cross_false _ _ (hv2_mem i) (hu2_mem j) hd.2.2.1 (hv2_lt i) (hu2_lt j) hc.2.2.1
        · exact hM2_cross_false _ _ (hv2_mem i) (hv2_mem j) hd.2.2.2 (hv2_lt i) (hv2_lt j) hc.2.2.2 }
  have ha_le : a ≤ betaStar G := le_betaStar M₁
  have hb_le : b ≤ betaStar (complement G) := le_betaStar M₂
  have hsum := nordhaus_gaddum_sum_upper G
  exact ⟨by omega, by omega⟩

/-- **Upper Sum Sharpness** (`n ≥ 3`): `∃ G, beta_*(G) + beta_*(Ḡ) = n / 2 + 1`. -/
theorem nordhaus_gaddum_sum_upper_sharp {n : Nat} (hn : 3 ≤ n) :
    ∃ G : Graph n, betaStar G + betaStar (complement G) = n / 2 + 1 := by
  refine ⟨witnessDisjointEdges n (n / 2), ?_⟩
  have h := witnessDisjointEdges_exact hn
  omega

/-- Helper: `((S + 1) / 2) * (S / 2) = S * S / 4` for all `S : Nat`. -/
private theorem balanced_prod_eq (S : Nat) :
    ((S + 1) / 2) * (S / 2) = S * S / 4 := by
  have hmod : S % 2 = 0 ∨ S % 2 = 1 := by omega
  rcases hmod with hm | hm
  · have h1 : (S + 1) / 2 = S / 2 := by omega
    have h2 : S = 2 * (S / 2) := by omega
    rw [h1]
    let k := S / 2
    change k * k = S * S / 4
    have hS : S * S = 4 * (k * k) := by
      have h2' : S = 2 * k := h2
      rw [h2']
      rw [Nat.mul_assoc 2 k (2 * k), ← Nat.mul_assoc k 2 k, Nat.mul_comm k 2,
          Nat.mul_assoc 2 k k, ← Nat.mul_assoc 2 2 (k * k)]
    rw [hS]
    omega
  · have h1 : (S + 1) / 2 = S / 2 + 1 := by omega
    have h2 : S = 2 * (S / 2) + 1 := by omega
    rw [h1]
    let k := S / 2
    change (k + 1) * k = S * S / 4
    have hS : S * S = 4 * ((k + 1) * k) + 1 := by
      have h2' : S = 2 * k + 1 := h2
      rw [h2']
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
      have hkk : (2 * k) * (2 * k) = 4 * (k * k) := by
        rw [Nat.mul_assoc 2 k (2 * k), ← Nat.mul_assoc k 2 k, Nat.mul_comm k 2,
            Nat.mul_assoc 2 k k, ← Nat.mul_assoc 2 2 (k * k)]
      have h4k : 4 * ((k + 1) * k) = 4 * (k * k) + 4 * k := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul]
      omega
    rw [hS]
    omega

/-- **Upper Product Sharpness** (`n ≥ 3`): `∃ G, beta_*(G) * beta_*(Ḡ) = (n / 2 + 1)^2 / 4`. -/
theorem nordhaus_gaddum_prod_upper_sharp {n : Nat} (hn : 3 ≤ n) :
    ∃ G : Graph n, betaStar G * betaStar (complement G) = (n / 2 + 1) * (n / 2 + 1) / 4 := by
  let S := n / 2 + 1
  let a := (S + 1) / 2
  let b := S / 2
  change ∃ G : Graph n, betaStar G * betaStar (complement G) = S * S / 4
  by_cases hb2 : 2 ≤ b
  · refine ⟨witnessSplit n a b, ?_⟩
    have h := witnessSplit_exact (n := n) (a := a) (b := b) (by omega) hb2 (by omega) (by omega)
    rw [h.1, h.2, balanced_prod_eq S]
  · -- When b < 2 (i.e. n = 3, 4, 5), b = 1 and a = n / 2!
    have hb1 : b = 1 := by omega
    have ha_eq : a = n / 2 := by omega
    refine ⟨witnessDisjointEdges n (n / 2), ?_⟩
    have h := witnessDisjointEdges_exact hn
    rw [h.1, h.2]
    have hbal := balanced_prod_eq S
    change a * b = S * S / 4 at hbal
    rw [ha_eq, hb1] at hbal
    exact hbal

/-! ## 8. Combined Main Nordhaus-Gaddum Theorem for `beta_*` -/

/--
**Main Theorem (OP-4 for Induced Matchings, `arXiv:1805.03334`):**
For every `n ≥ 3` and every graph `G` on `n` vertices:
1. `1 ≤ beta_*(G) + beta_*(Ḡ) ≤ n / 2 + 1`
2. `0 ≤ beta_*(G) * beta_*(Ḡ) ≤ (n / 2 + 1)^2 / 4`
And all four bounds are sharp for every `n ≥ 3`.
-/
theorem induced_matching_nordhaus_gaddum (n : Nat) (hn : 3 ≤ n) :
    (∀ G : Graph n,
      1 ≤ betaStar G + betaStar (complement G) ∧
      betaStar G + betaStar (complement G) ≤ n / 2 + 1 ∧
      betaStar G * betaStar (complement G) ≤ (n / 2 + 1) * (n / 2 + 1) / 4) ∧
    (∃ G : Graph n, betaStar G + betaStar (complement G) = 1 ∧
      betaStar G * betaStar (complement G) = 0) ∧
    (∃ G : Graph n, betaStar G + betaStar (complement G) = n / 2 + 1) ∧
    (∃ G : Graph n, betaStar G * betaStar (complement G) = (n / 2 + 1) * (n / 2 + 1) / 4) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G
    exact ⟨nordhaus_gaddum_sum_lower (by omega) G,
           nordhaus_gaddum_sum_upper G,
           nordhaus_gaddum_prod_upper G⟩
  · exact nordhaus_gaddum_lower_sharp (by omega)
  · exact nordhaus_gaddum_sum_upper_sharp hn
  · exact nordhaus_gaddum_prod_upper_sharp hn

#print axioms InducedMatching.unique_neighbor_in_VM
#print axioms betaStar_n0
#print axioms betaStar_n1
#print axioms nordhaus_gaddum_n2
#print axioms nordhaus_gaddum_sum_lower
#print axioms nordhaus_gaddum_sum_upper
#print axioms nordhaus_gaddum_prod_upper
#print axioms nordhaus_gaddum_lower_sharp
#print axioms nordhaus_gaddum_sum_upper_sharp
#print axioms nordhaus_gaddum_prod_upper_sharp
#print axioms induced_matching_nordhaus_gaddum

end InducedMatchingNG
