import Mathlib

open CategoryTheory CategoryTheory.Abelian IsLocalRing

namespace H1AnnihilatorCyclic

universe u

section Helpers

theorem ext_one_extend_of_subsingleton {R : Type u} [Ring R] (X : ModuleCat.{u} R)
    {T : ShortComplex (ModuleCat.{u} R)} (hT : T.ShortExact)
    (h : Subsingleton (Abelian.Ext T.X₃ X 1)) (f : T.X₁ ⟶ X) :
    ∃ g : T.X₂ ⟶ X, T.f ≫ g = f := by
  obtain ⟨v, hv⟩ := Abelian.Ext.contravariant_sequence_exact₁ hT X (Abelian.Ext.mk₀ f)
    (add_zero 1) (Subsingleton.elim _ _)
  refine ⟨Abelian.Ext.homEquiv₀ v, (Abelian.Ext.mk₀_bijective _ _).injective ?_⟩
  simpa only [← Abelian.Ext.mk₀_comp_mk₀, Abelian.Ext.mk₀_homEquiv₀_apply] using hv

theorem shortExact_ker_surj {R : Type u} [Ring R] {F N : ModuleCat.{u} R}
    (p : F →ₗ[R] N) (hp : Function.Surjective p) :
    (ShortComplex.mk (ModuleCat.ofHom (LinearMap.ker p).subtype) (ModuleCat.ofHom p)
      (by ext x; exact x.2)).ShortExact :=
  { exact := by
      rw [ShortComplex.moduleCat_exact_iff]
      intro x hx
      exact ⟨⟨x, hx⟩, rfl⟩
    mono_f := (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
    epi_g := (ModuleCat.epi_iff_surjective _).mpr hp }

theorem exists_minimal_free_cover {A : Type u} [CommRing A] [IsLocalRing A]
    (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    ∃ (r : ℕ) (p : (Fin r → A) →ₗ[A] M), Function.Surjective p ∧
      LinearMap.ker p ≤ maximalIdeal A • (⊤ : Submodule A (Fin r → A)) := by
  let mM : Submodule A M := maximalIdeal A • ⊤
  let Q := M ⧸ mM
  have hQ_fin : Module.Finite A Q := Module.Finite.quotient A mM
  have hQ_tor : Module.IsTorsionBySet A Q (maximalIdeal A) := by
    intro q a
    induction q using Submodule.Quotient.induction_on with
    | H x =>
      change Submodule.Quotient.mk (a.1 • x) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_smul a.2 Submodule.mem_top
  let : Module (ResidueField A) Q := hQ_tor.module
  have : Module.Finite (ResidueField A) Q := by
    obtain ⟨s, hs⟩ := hQ_fin.fg_top
    refine ⟨⟨s, ?_⟩⟩
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Submodule.span A (s : Set Q) := by rw [hs]; trivial
    refine Submodule.span_induction (fun y hy => Submodule.subset_span hy)
      (Submodule.zero_mem _) (fun u v _ _ hu hv => Submodule.add_mem _ hu hv)
      (fun a u _ hu => Submodule.smul_mem _ (residue A a) hu) hx
  let b := Module.Free.chooseBasis (ResidueField A) Q
  have : Finite (Module.Free.ChooseBasisIndex (ResidueField A) Q) := Module.Finite.finite_basis b
  let : Fintype (Module.Free.ChooseBasisIndex (ResidueField A) Q) := Fintype.ofFinite _
  let r := Fintype.card (Module.Free.ChooseBasisIndex (ResidueField A) Q)
  let eFin := (Fintype.equivFin (Module.Free.ChooseBasisIndex (ResidueField A) Q)).symm
  let bFin : Module.Basis (Fin r) (ResidueField A) Q := b.reindex eFin.symm
  have hlift : ∀ i : Fin r, ∃ x : M, Submodule.Quotient.mk x = bFin i :=
    fun i => Submodule.Quotient.mk_surjective mM (bFin i)
  choose xs hxs using hlift
  let p : (Fin r → A) →ₗ[A] M :=
    { toFun := fun v => ∑ i : Fin r, v i • xs i
      map_add' := fun u v => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a v => by simp [Finset.smul_sum, mul_smul] }
  have hp_surj : Function.Surjective p := by
    rw [← LinearMap.range_eq_top]
    have hsup : LinearMap.range p ⊔ maximalIdeal A • (⊤ : Submodule A M) = ⊤ := by
      rw [eq_top_iff]
      intro y _
      have hyQ : (Submodule.Quotient.mk y : Q) = ∑ i : Fin r, (bFin.repr (Submodule.Quotient.mk y) i) • bFin i :=
        (bFin.sum_repr (Submodule.Quotient.mk y)).symm
      have hcoeff : ∀ i : Fin r, ∃ a : A, residue A a = bFin.repr (Submodule.Quotient.mk y) i :=
        fun i => Ideal.Quotient.mk_surjective _
      choose cs hcs using hcoeff
      let z : M := p cs
      have hz_sub : y - z ∈ mM := by
        rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
        rw [hyQ]
        change (∑ i : Fin r, bFin.repr (Submodule.Quotient.mk y) i • bFin i) =
          mM.mkQ (∑ i : Fin r, cs i • xs i)
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hcs i, ← hxs i]
        rfl
      have hy_eq : y = z + (y - z) := by abel
      rw [hy_eq]
      exact Submodule.add_mem_sup ⟨cs, rfl⟩ hz_sub
    have hjac : maximalIdeal A ≤ Ideal.jacobson (⊥ : Ideal A) := by
      rw [IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal A) bot_ne_top]
    let Rng := LinearMap.range p
    have hQ_fg : (⊤ : Submodule A (M ⧸ Rng)).FG := (Module.Finite.quotient A Rng).fg_top
    have hQ_le : (⊤ : Submodule A (M ⧸ Rng)) ≤ maximalIdeal A • (⊤ : Submodule A (M ⧸ Rng)) := by
      intro q _
      induction q using Submodule.Quotient.induction_on with
      | H y =>
        have hy : y ∈ Rng ⊔ maximalIdeal A • (⊤ : Submodule A M) := by rw [hsup]; trivial
        rw [Submodule.mem_sup] at hy
        obtain ⟨y1, hy1, y2, hy2, rfl⟩ := hy
        have hmk1 : (Submodule.Quotient.mk (y1 + y2) : M ⧸ Rng) = Submodule.Quotient.mk y2 := by
          rw [Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero Rng).mpr hy1, zero_add]
        rw [hmk1]
        refine Submodule.smul_induction_on hy2 (fun a ha m _ => ?_) (fun u v hu hv => by
          rw [Submodule.Quotient.mk_add]; exact add_mem hu hv)
        change a • (Submodule.Quotient.mk m : M ⧸ Rng) ∈ maximalIdeal A • (⊤ : Submodule A (M ⧸ Rng))
        exact Submodule.smul_mem_smul ha Submodule.mem_top
    have hQ_bot : (⊤ : Submodule A (M ⧸ Rng)) = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (M := M ⧸ Rng) (maximalIdeal A)
        (⊤ : Submodule A (M ⧸ Rng)) hQ_fg hQ_le hjac
    rw [eq_top_iff]
    intro y _
    have hy0 : (Submodule.Quotient.mk y : M ⧸ Rng) = 0 :=
      (Submodule.mem_bot A).mp (hQ_bot ▸ Submodule.mem_top)
    exact (Submodule.Quotient.mk_eq_zero Rng).mp hy0
  have hp_min : LinearMap.ker p ≤ maximalIdeal A • (⊤ : Submodule A (Fin r → A)) := by
    intro v hv
    have hvQ : (0 : Q) = ∑ i : Fin r, (residue A (v i)) • bFin i := by
      have h0 : mM.mkQ (p v) = (0 : Q) := by rw [hv, map_zero]
      rw [← h0]
      change mM.mkQ (∑ i : Fin r, v i • xs i) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hxs i]
      rfl
    have hvi : ∀ i : Fin r, v i ∈ maximalIdeal A := by
      intro i
      have hli := bFin.linearIndependent
      have hzero : (∑ j : Fin r, (residue A (v j)) • bFin j) = 0 := hvQ.symm
      have hc0 : residue A (v i) = 0 := Fintype.linearIndependent_iff.mp hli (fun j => residue A (v j)) hzero i
      exact (Ideal.Quotient.eq_zero_iff_mem).mp hc0
    have hdecomp : v = ∑ i : Fin r, v i • Pi.single i (1 : A) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hdecomp]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (hvi i) Submodule.mem_top
  exact ⟨r, p, hp_surj, hp_min⟩

theorem socle_le_principal_of_ext_one_ring {A : Type u} [CommRing A] [IsLocalRing A]
    {t : ℕ} {X : ModuleCat.{u} A} (w : (Fin t → A) →ₗ[A] X) (hw : Function.Surjective w)
    (hExt : Subsingleton (Abelian.Ext X (ModuleCat.of A A) 1))
    (j : Fin t) (b : A) (hb_ker : Pi.single j b ∈ LinearMap.ker w)
    (hb_not_rad : (⟨Pi.single j b, hb_ker⟩ : LinearMap.ker w) ∉
      (maximalIdeal A • (⊤ : Submodule A (LinearMap.ker w))))
    (s : A) (hs : ∀ a ∈ maximalIdeal A, a * s = 0) :
    s ∈ Ideal.span {b} := by
  let W := LinearMap.ker w
  let c : W := ⟨Pi.single j b, hb_ker⟩
  let mW : Submodule A W := maximalIdeal A • ⊤
  let Q := W ⧸ mW
  have hQ_tor : Module.IsTorsionBySet A Q (maximalIdeal A) := by
    intro x r
    induction x using Submodule.Quotient.induction_on with
    | H y =>
      change Submodule.Quotient.mk (r.1 • y) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_smul r.2 Submodule.mem_top
  let : Module (ResidueField A) Q := hQ_tor.module
  have hsmul_mk : ∀ (r : A) (x : Q), (residue A r) • x = r • x := fun _ _ => rfl
  have hcQ : (Submodule.Quotient.mk c : Q) ≠ 0 := fun h0 =>
    hb_not_rad ((Submodule.Quotient.mk_eq_zero mW).mp h0)
  let bQ := Module.Free.chooseBasis (ResidueField A) Q
  have hrepr_ne : bQ.repr (Submodule.Quotient.mk c : Q) ≠ 0 := fun h =>
    hcQ (bQ.repr.injective (by simpa using h))
  obtain ⟨i₀, hi₀⟩ : ∃ i, bQ.repr (Submodule.Quotient.mk c : Q) i ≠ 0 := by
    by_contra h
    push Not at h
    exact hrepr_ne (Finsupp.ext h)
  let lk : Q →ₗ[ResidueField A] ResidueField A := bQ.coord i₀
  let l1 : Q →ₗ[ResidueField A] ResidueField A := (lk (Submodule.Quotient.mk c))⁻¹ • lk
  have hl1 : l1 (Submodule.Quotient.mk c) = 1 := inv_mul_cancel₀ hi₀
  let mulS : ResidueField A →ₗ[A] A :=
    (maximalIdeal A).liftQ (LinearMap.toSpanSingleton A A s) (by
      intro a ha
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul]
      exact hs a ha)
  let f : W →ₗ[A] A :=
    { toFun := fun x => mulS (l1 (Submodule.Quotient.mk x))
      map_add' := fun x y => by rw [Submodule.Quotient.mk_add, map_add, map_add]
      map_smul' := fun r x => by
        change mulS (l1 (r • (Submodule.Quotient.mk x : Q))) = r * mulS (l1 (Submodule.Quotient.mk x))
        rw [← hsmul_mk r (Submodule.Quotient.mk x), l1.map_smul]
        exact mulS.map_smul r _ }
  have hfc : f c = s := by
    change mulS (l1 (Submodule.Quotient.mk c)) = s
    rw [hl1]
    exact (Submodule.liftQ_apply (maximalIdeal A) (LinearMap.toSpanSingleton A A s) (1 : A)).trans
      (one_smul A s)
  have hSE := shortExact_ker_surj (F := ModuleCat.of A (Fin t → A)) w hw
  obtain ⟨g, hg⟩ := ext_one_extend_of_subsingleton (ModuleCat.of A A) hSE hExt (ModuleCat.ofHom f)
  have hgc : g.hom c.1 = s := by
    have hgx := congrArg (fun h : ModuleCat.of A W ⟶ ModuleCat.of A A => h.hom c) hg
    simpa [hfc] using hgx
  have h1 : c.1 = b • Pi.single j (1 : A) := by ext i; simp [c, Pi.single_apply]
  rw [h1, map_smul, smul_eq_mul] at hgc
  rw [← hgc]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton b))

end Helpers

section TheoremF_AnnihilatorSocleDichotomy

/-- **Theorem F (Annihilator–Socle Dichotomy)**.
Over ANY commutative local ring `(A, m, k)` (no Noetherian or Artinian hypothesis!), if `M`
is a nonzero finitely generated `A`-module with `Ext¹_A(M, A) = 0`, then for EVERY `b ∈ ann_A(M)`:
either `b ∈ m²`, OR `soc(A) ⊆ (b)A`. -/
theorem mem_maximalIdeal_sq_or_socle_le_principal_of_annihilator {A : Type u} [CommRing A]
    [IsLocalRing A] (M : ModuleCat.{u} A) [Module.Finite A M] [Nontrivial M]
    (hExt : Subsingleton (Abelian.Ext M (ModuleCat.of A A) 1))
    (b : A) (hb : ∀ x : M, b • x = 0) :
    b ∈ maximalIdeal A ^ 2 ∨ (∀ s : A, (∀ a ∈ maximalIdeal A, a * s = 0) → s ∈ Ideal.span {b}) := by
  obtain ⟨r, p, hp_surj, hp_min⟩ := exists_minimal_free_cover (A := A) M
  have hr : 0 < r := by
    by_contra hr0
    have hrz : r = 0 := by omega
    subst hrz
    obtain ⟨x, y, hxy⟩ := exists_pair_ne M
    obtain ⟨u, rfl⟩ := hp_surj x
    obtain ⟨v, rfl⟩ := hp_surj y
    exact hxy (congrArg p (funext fun i => Fin.elim0 i))
  let j0 : Fin r := ⟨0, hr⟩
  have hb_ker : Pi.single j0 b ∈ LinearMap.ker p := by
    rw [LinearMap.mem_ker]
    have h1 : Pi.single j0 b = b • Pi.single j0 (1 : A) := by ext i; simp [Pi.single_apply]
    rw [h1, map_smul]
    exact hb _
  by_cases hrad : (⟨Pi.single j0 b, hb_ker⟩ : LinearMap.ker p) ∈
      (maximalIdeal A • (⊤ : Submodule A (LinearMap.ker p)))
  · left
    have hc_mK : Pi.single j0 b ∈ maximalIdeal A • LinearMap.ker p := by
      have hmap : ∀ z : LinearMap.ker p,
          z ∈ (maximalIdeal A • (⊤ : Submodule A (LinearMap.ker p))) →
          z.1 ∈ maximalIdeal A • LinearMap.ker p := by
        intro z hz
        refine Submodule.smul_induction_on hz (fun a ha u _ => Submodule.smul_mem_smul ha u.2)
          (fun u v hu hv => add_mem hu hv)
      exact hmap _ hrad
    have hc_m2 : Pi.single j0 b ∈ maximalIdeal A ^ 2 • (⊤ : Submodule A (Fin r → A)) := by
      have hle : maximalIdeal A • LinearMap.ker p ≤ maximalIdeal A ^ 2 • (⊤ : Submodule A (Fin r → A)) := by
        calc maximalIdeal A • LinearMap.ker p
            ≤ maximalIdeal A • (maximalIdeal A • (⊤ : Submodule A (Fin r → A))) :=
              Submodule.smul_mono le_rfl hp_min
          _ = (maximalIdeal A * maximalIdeal A) • (⊤ : Submodule A (Fin r → A)) := (mul_smul _ _ _).symm
          _ = maximalIdeal A ^ 2 • (⊤ : Submodule A (Fin r → A)) := by rw [pow_two]
      exact hle hc_mK
    have hcoord : ∀ v : Fin r → A, v ∈ maximalIdeal A ^ 2 • (⊤ : Submodule A (Fin r → A)) →
        v j0 ∈ maximalIdeal A ^ 2 := by
      intro v hv
      refine Submodule.smul_induction_on hv (fun a ha u _ => Ideal.mul_mem_right (u j0) _ ha)
        (fun u v hu hv => add_mem hu hv)
    simpa [Pi.single_apply] using hcoord (Pi.single j0 b) hc_m2
  · right
    exact fun s hs => socle_le_principal_of_ext_one_ring p hp_surj hExt j0 b hb_ker hrad s hs

/-- **Corollary F1**: Over any commutative local ring `(A, m, k)`, if `M` is a nonzero finite
module with `Ext¹_A(M, A) = 0` and `soc(A) ⊈ ann_A(M)`, then `ann_A(M) ⊆ m²`. -/
theorem annihilator_le_maximalIdeal_sq_of_not_socle_le {A : Type u} [CommRing A] [IsLocalRing A]
    (M : ModuleCat.{u} A) [Module.Finite A M] [Nontrivial M]
    (hExt : Subsingleton (Abelian.Ext M (ModuleCat.of A A) 1))
    (hsoc : ∃ s : A, (∀ a ∈ maximalIdeal A, a * s = 0) ∧ s ∉ Module.annihilator A M) :
    Module.annihilator A M ≤ maximalIdeal A ^ 2 := by
  intro b hb
  have hb_kill : ∀ x : M, b • x = 0 := Module.mem_annihilator.mp hb
  rcases mem_maximalIdeal_sq_or_socle_le_principal_of_annihilator M hExt b hb_kill with h2 | hcov
  · exact h2
  · exfalso
    obtain ⟨s, hs_soc, hs_not_ann⟩ := hsoc
    have hs_span : s ∈ Ideal.span {b} := hcov s hs_soc
    have hle : Ideal.span {b} ≤ Module.annihilator A M :=
      (Ideal.span_singleton_le_iff_mem _).mpr hb
    exact hs_not_ann (hle hs_span)

/-- **Corollary F2 (Obstruction for `A/(x)`-modules, e.g. `T₁ = k[x,y]/(x², xy³, y⁴)`)**:
If `b ∈ m \ m²` and `soc(A) ⊈ (b)A`, then NO nonzero finite `A`-module killed by `b`
can satisfy `Ext¹_A(M, A) = 0`. -/
theorem subsingleton_of_killed_by_non_sq_no_socle {A : Type u} [CommRing A] [IsLocalRing A]
    (b : A) (hb_not_m2 : b ∉ maximalIdeal A ^ 2)
    (hsoc : ∃ s : A, (∀ a ∈ maximalIdeal A, a * s = 0) ∧ s ∉ Ideal.span {b})
    (M : ModuleCat.{u} A) [Module.Finite A M]
    (hb_kill : ∀ x : M, b • x = 0)
    (hExt : Subsingleton (Abelian.Ext M (ModuleCat.of A A) 1)) :
    Subsingleton M := by
  by_contra hnot
  have : Nontrivial M := not_subsingleton_iff_nontrivial.mp hnot
  rcases mem_maximalIdeal_sq_or_socle_le_principal_of_annihilator M hExt b hb_kill with h2 | hcov
  · exact hb_not_m2 h2
  · obtain ⟨s, hs_soc, hs_not⟩ := hsoc
    exact hs_not (hcov s hs_soc)

end TheoremF_AnnihilatorSocleDichotomy

section TheoremG_CyclicModulesFree

/-- **Theorem G (Freeness of ALL Cyclic Modules with `Ext¹_A(M, A) = 0`)**.
Let `(A, m, k)` be a commutative Noetherian local ring such that `soc(A)` is NOT contained
in any proper principal ideal `(b)A` (`b ∈ m`) — for example, any truncated polynomial ring
`k[x₁,...,xₑ]/m^s` with `e ≥ 2, s ≥ 2`.
Then EVERY cyclic module `M` (admitting a surjection `A → M`) with `Ext¹_A(M, A) = 0` is FREE!
(No `Ext^i(M, M)` or higher `Ext^i(M, A)` hypothesis needed.) -/
theorem free_of_cyclic_of_no_principal_socle {A : Type u} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A]
    (hno_prin : ∀ b ∈ maximalIdeal A, ∃ s : A, (∀ a ∈ maximalIdeal A, a * s = 0) ∧ s ∉ Ideal.span {b})
    (M : ModuleCat.{u} A) (p : A →ₗ[A] M) (hp : Function.Surjective p)
    (hExt : Subsingleton (Abelian.Ext M (ModuleCat.of A A) 1)) :
    Module.Free A M := by
  let I : Ideal A := LinearMap.ker p
  by_cases hIbot : I = ⊥
  · have hbij : Function.Bijective p := ⟨LinearMap.ker_eq_bot.mp hIbot, hp⟩
    exact Module.Free.of_equiv (LinearEquiv.ofBijective p hbij)
  · by_cases hItop : I = ⊤
    · -- M = 0 is free
      have hsub : Subsingleton M := by
        refine ⟨fun x y => ?_⟩
        obtain ⟨a, rfl⟩ := hp x
        obtain ⟨b, rfl⟩ := hp y
        have ha : p a = 0 := LinearMap.mem_ker.mp (show a ∈ I by rw [hItop]; trivial)
        have hb : p b = 0 := LinearMap.mem_ker.mp (show b ∈ I by rw [hItop]; trivial)
        rw [ha, hb]
      have e : (Fin 0 → A) ≃ₗ[A] M :=
        { toFun := fun _ => 0
          invFun := fun _ i => Fin.elim0 i
          left_inv := fun _ => funext fun i => Fin.elim0 i
          right_inv := fun x => Subsingleton.elim _ _
          map_add' := fun _ _ => (add_zero 0).symm
          map_smul' := fun _ _ => (smul_zero _).symm }
      exact Module.Free.of_equiv e
    · -- ⊥ ≠ I ≠ ⊤, so I ≤ maximalIdeal A; by Nakayama pick b ∈ I \ (m • I)
      exfalso
      have hI_le_m : I ≤ maximalIdeal A := IsLocalRing.le_maximalIdeal hItop
      have hI_ne_mI : I ≠ maximalIdeal A • I := by
        intro heq
        have hjac : maximalIdeal A ≤ Ideal.jacobson (⊥ : Ideal A) := by
          rw [IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal A) bot_ne_top]
        have hI_fg : I.FG := IsNoetherian.noetherian I
        have hbot := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal A) I
          hI_fg (by rw [← heq]) hjac
        exact hIbot hbot
      have hb_ex : ∃ b ∈ I, b ∉ maximalIdeal A • I := by
        by_contra h
        push Not at h
        apply hI_ne_mI
        exact le_antisymm h Submodule.smul_le_right
      obtain ⟨b, hbI, hb_not_mI⟩ := hb_ex
      -- Transport p : A → M to p' : (Fin 1 → A) → M
      let p' : (Fin 1 → A) →ₗ[A] M :=
        { toFun := fun v => p (v 0)
          map_add' := fun u v => p.map_add (u 0) (v 0)
          map_smul' := fun a v => p.map_smul a (v 0) }
      have hp'_surj : Function.Surjective p' := fun y => by
        obtain ⟨a, rfl⟩ := hp y
        exact ⟨fun _ => a, rfl⟩
      have hb_ker : Pi.single (0 : Fin 1) b ∈ LinearMap.ker p' := by
        rw [LinearMap.mem_ker]
        simpa [p', Pi.single_apply] using LinearMap.mem_ker.mp hbI
      have hb_not_rad : (⟨Pi.single (0 : Fin 1) b, hb_ker⟩ : LinearMap.ker p') ∉
          (maximalIdeal A • (⊤ : Submodule A (LinearMap.ker p'))) := by
        intro hmem
        have hmap : ∀ z : LinearMap.ker p',
            z ∈ (maximalIdeal A • (⊤ : Submodule A (LinearMap.ker p'))) →
            z.1 0 ∈ maximalIdeal A • I := by
          intro z hz
          refine Submodule.smul_induction_on hz ?_ (fun u v hu hv => add_mem hu hv)
          intro a ha u _
          have hu0 : u.1 0 ∈ I := u.2
          exact Submodule.smul_mem_smul ha hu0
        have hb_in := hmap _ hmem
        simpa [Pi.single_apply] using hb_in |> fun h => hb_not_mI h
      obtain ⟨s, hs_soc, hs_not⟩ := hno_prin b (hI_le_m hbI)
      exact hs_not (socle_le_principal_of_ext_one_ring p' hp'_surj hExt 0 b hb_ker hb_not_rad s hs_soc)

end TheoremG_CyclicModulesFree

end H1AnnihilatorCyclic
