module

public import Petersen1891.Defs
import Mathlib

open SimpleGraph Finset

namespace BergeFulkersonConjecture

/-- Every walk from inside `S` to outside `S` must traverse an edge leaving `S`. -/
private lemma walk_exists_crossing_edge {V : Type*} {G : SimpleGraph V} {S : Set V}
    {x y : V} (p : G.Walk x y) (hx : x ∈ S) (hy : y ∉ S) :
    ∃ u v : V, u ∈ S ∧ v ∉ S ∧ G.Adj u v ∧ s(u, v) ∈ p.edges := by
  induction p with
  | nil => exact absurd hx hy
  | @cons a b c hab q ih =>
    by_cases hb : b ∈ S
    · obtain ⟨u, v, hu, hv, huv, hmem⟩ := ih hb hy
      exact ⟨u, v, hu, hv, huv, List.mem_cons_of_mem _ hmem⟩
    · exact ⟨a, b, hx, hb, hab, List.mem_cons_self⟩

/-- **Petersen's theorem (1891): every bridgeless cubic graph has a perfect matching.** -/
public theorem berge_fulkerson_conjecture.variants.petersen
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcubic : IsCubic G) (hbridgeless : G.IsBridgeless) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical
  rw [SimpleGraph.tutte]
  intro u
  rw [SimpleGraph.IsTutteViolator, not_lt]
  set D : G.Subgraph := (⊤ : G.Subgraph).deleteVerts u
  set H : SimpleGraph D.verts := D.coe
  set U : Finset V := u.toFinset
  -- Vertex finset of a connected component `c` of `H = G - u`
  let compVerts (c : H.ConnectedComponent) : Finset V :=
    Finset.univ.filter fun v => ∃ hv : v ∈ D.verts, H.connectedComponentMk ⟨v, hv⟩ = c
  -- Cut edges from `c` to `U` as ordered pairs `(v, w) ∈ compVerts c × U`
  let cut (c : H.ConnectedComponent) : Finset (V × V) :=
    (compVerts c ×ˢ U).filter fun p => G.Adj p.1 p.2
  have hmem_D_iff : ∀ v : V, v ∈ D.verts ↔ v ∉ u := by
    intro v
    simp [D]
  have hcomp_disj_U : ∀ c : H.ConnectedComponent, Disjoint (compVerts c) U := by
    intro c
    rw [Finset.disjoint_left]
    intro v hv hvu
    simp only [compVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨hvD, _⟩ := hv
    exact (hmem_D_iff v).mp hvD (Set.mem_toFinset.mp hvu)
  have hcomp_adj : ∀ (c : H.ConnectedComponent) {v w : V},
      v ∈ compVerts c → G.Adj v w → w ∈ compVerts c ∨ w ∈ U := by
    intro c v w hv hvw
    by_cases hwu : w ∈ u
    · exact Or.inr (Set.mem_toFinset.mpr hwu)
    · left
      simp only [compVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      obtain ⟨hvD, hvc⟩ := hv
      have hwD : w ∈ D.verts := (hmem_D_iff w).mpr hwu
      refine ⟨hwD, ?_⟩
      have hadjH : H.Adj ⟨v, hvD⟩ ⟨w, hwD⟩ := by
        simp [H, D, hvw, (hmem_D_iff v).mp hvD, hwu]
      rw [← hvc]
      exact (ConnectedComponent.eq.mpr hadjH.symm.reachable)
  have hcomp_card : ∀ c : H.ConnectedComponent, (compVerts c).card = c.supp.ncard := by
    intro c
    have hset : (compVerts c : Set V) = Subtype.val '' c.supp := by
      ext v
      simp only [compVerts, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_image, ConnectedComponent.mem_supp_iff]
      constructor
      · rintro ⟨hvD, hvc⟩
        exact ⟨⟨v, hvD⟩, hvc, rfl⟩
      · rintro ⟨⟨w, hwD⟩, hwc, rfl⟩
        exact ⟨hwD, hwc⟩
    rw [← Set.ncard_coe_finset, hset, Set.ncard_image_of_injective _ Subtype.val_injective]
  have hcomp_pairwise_disj : Pairwise fun c₁ c₂ : H.ConnectedComponent =>
      Disjoint (compVerts c₁) (compVerts c₂) := by
    intro c₁ c₂ hne
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    simp only [compVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
    obtain ⟨hvD₁, h₁⟩ := hv₁
    obtain ⟨hvD₂, h₂⟩ := hv₂
    exact hne (h₁.symm.trans h₂)
  -- For every odd component `c`, `3 ≤ (cut c).card`
  have hcut_ge_three : ∀ c ∈ H.oddComponents, 3 ≤ (cut c).card := by
    intro c hc
    have hcard_odd : Odd (compVerts c).card := by
      rw [hcomp_card c]
      exact hc
    -- Sum of G-degrees of vertices in `compVerts c` splits into internal + cut edges
    have hdeg_split : ∀ v ∈ compVerts c,
        G.degree v = ((compVerts c).filter (G.Adj v)).card + (U.filter (G.Adj v)).card := by
      intro v hv
      rw [← Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter (hcomp_disj_U c))]
      rw [← Finset.filter_union]
      rw [SimpleGraph.degree]
      congr 1
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_union]
      exact ⟨fun hvw => ⟨hcomp_adj c hv hvw, hvw⟩, fun h => h.2⟩
    have hsum_deg : 3 * (compVerts c).card =
        (∑ v ∈ compVerts c, ((compVerts c).filter (G.Adj v)).card) + (cut c).card := by
      have h1 : ∑ v ∈ compVerts c, G.degree v = 3 * (compVerts c).card := by
        rw [Finset.sum_congr rfl fun v _ => hcubic v, Finset.sum_const, smul_eq_mul, mul_comm]
      have h2 : ∑ v ∈ compVerts c, G.degree v =
          (∑ v ∈ compVerts c, ((compVerts c).filter (G.Adj v)).card) +
          ∑ v ∈ compVerts c, (U.filter (G.Adj v)).card := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl hdeg_split
      have hcut_sum : (cut c).card = ∑ v ∈ compVerts c, (U.filter (G.Adj v)).card := by
        rw [Finset.card_eq_sum_ones]
        trans ∑ v ∈ compVerts c, ∑ w ∈ U, if G.Adj v w then 1 else 0
        · simp only [cut, Finset.sum_filter, Finset.sum_product]
        · refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
            mul_one]
      omega
    -- The internal degree sum is even (handshaking lemma on the induced graph on `compVerts c`)
    have hinternal_even : Even (∑ v ∈ compVerts c, ((compVerts c).filter (G.Adj v)).card) := by
      let Gc : SimpleGraph (compVerts c) := G.induce (compVerts c : Set V)
      have hshake := Gc.sum_degrees_eq_twice_card_edges
      have hsum_eq : ∑ v ∈ compVerts c, ((compVerts c).filter (G.Adj v)).card =
          ∑ v : compVerts c, Gc.degree v := by
        rw [← Finset.sum_attach (compVerts c)]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [SimpleGraph.degree]
        refine Finset.card_bij (fun w hw => ⟨w, (Finset.mem_filter.mp hw).1⟩) ?_ ?_ ?_
        · intro w hw
          simp only [Finset.mem_filter] at hw
          simp [Gc, hw.2]
        · intro w₁ _ w₂ _ h
          exact congrArg Subtype.val h
        · intro w hw
          simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj, Gc] at hw
          exact ⟨w.1, Finset.mem_filter.mpr ⟨w.2, hw⟩, rfl⟩
      rw [hsum_eq, hshake]
      exact even_two_mul _
    have hcut_odd : Odd (cut c).card := by
      have h3_odd : Odd (3 * (compVerts c).card) := Odd.mul (by decide) hcard_odd
      obtain ⟨a, ha⟩ := hinternal_even
      obtain ⟨b, hb⟩ := h3_odd
      exact ⟨b - a, by omega⟩
    have hcut_ne_one : (cut c).card ≠ 1 := by
      intro hcard1
      obtain ⟨⟨v₀, w₀⟩, hcut_eq⟩ := Finset.card_eq_one.mp hcard1
      have hmem0 : (v₀, w₀) ∈ cut c := by rw [hcut_eq]; exact Finset.mem_singleton_self _
      simp only [cut, Finset.mem_filter, Finset.mem_product] at hmem0
      obtain ⟨⟨hv₀, hw₀⟩, hadj₀⟩ := hmem0
      have hbridge : G.IsBridge s(v₀, w₀) := by
        rw [SimpleGraph.isBridge_iff_forall_walk_mem_edges]
        intro p
        have hw₀_not : w₀ ∉ (compVerts c : Set V) :=
          Finset.disjoint_right.mp (hcomp_disj_U c) hw₀
        obtain ⟨a, b, ha, hb, hab, he⟩ := walk_exists_crossing_edge p hv₀ hw₀_not
        have hbU : b ∈ U := (hcomp_adj c ha hab).resolve_left hb
        have hab_mem : (a, b) ∈ cut c :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hbU⟩, hab⟩
        rw [hcut_eq, Finset.mem_singleton, Prod.mk.injEq] at hab_mem
        rcases hab_mem with ⟨rfl, rfl⟩
        exact he
      exact hbridgeless s(v₀, w₀) hadj₀ hbridge
    obtain ⟨t, ht⟩ := hcut_odd
    omega
  -- Double counting: 3 * |oddComponents| ≤ ∑_{c ∈ odd} |cut c| ≤ 3 * |U|
  set O : Finset H.ConnectedComponent := H.oddComponents.toFinset
  have hcut_disj : Set.PairwiseDisjoint (O : Set H.ConnectedComponent) cut := by
    intro c₁ _ c₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [cut, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
    exact Finset.disjoint_left.mp (hcomp_pairwise_disj hne) hp₁.1.1 hp₂.1.1
  have hbiUnion_sub : O.biUnion cut ⊆ (Finset.univ ×ˢ U).filter fun p => G.Adj p.1 p.2 := by
    intro p hp
    rw [Finset.mem_biUnion] at hp
    obtain ⟨c, _, hpc⟩ := hp
    simp only [cut, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hpc ⊢
    exact ⟨hpc.1.2, hpc.2⟩
  have htotal_cut : ((Finset.univ ×ˢ U).filter fun p => G.Adj p.1 p.2).card = 3 * U.card := by
    trans ∑ w ∈ U, ∑ v : V, if G.Adj v w then 1 else 0
    · rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product_right]
    · have hinner : ∀ w ∈ U, (∑ v : V, if G.Adj v w then 1 else 0) = 3 := by
        intro w _
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
          mul_one]
        have hfilt : (Finset.univ.filter fun v : V => G.Adj v w) = G.neighborFinset w := by
          ext v
          simp [SimpleGraph.adj_comm]
        rw [hfilt, ← SimpleGraph.degree, hcubic w]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_comm]
  have hineq : 3 * O.card ≤ 3 * U.card := by
    calc 3 * O.card
        = ∑ _c ∈ O, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ c ∈ O, (cut c).card := Finset.sum_le_sum fun c hc =>
          hcut_ge_three c (Set.mem_toFinset.mp hc)
      _ = (O.biUnion cut).card := (Finset.card_biUnion hcut_disj).symm
      _ ≤ ((Finset.univ ×ˢ U).filter fun p => G.Adj p.1 p.2).card :=
          Finset.card_le_card hbiUnion_sub
      _ = 3 * U.card := htotal_cut
  have hcard_le : O.card ≤ U.card := by omega
  have hO_ncard : H.oddComponents.ncard = O.card := by
    rw [Set.ncard_eq_toFinset_card']
  have hU_ncard : u.ncard = U.card := by
    rw [Set.ncard_eq_toFinset_card']
  omega

end BergeFulkersonConjecture
