import Mathlib

open CategoryTheory CategoryTheory.Abelian IsLocalRing

namespace H1TachikawaAnnihilator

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

theorem exists_nonzero_socle_of_artinian {A : Type u} [CommRing A] [IsLocalRing A]
    [IsArtinianRing A] (M : Type u) [AddCommGroup M] [Module A M] [Nontrivial M] :
    ∃ s : M, s ≠ 0 ∧ ∀ a ∈ maximalIdeal A, a • s = 0 := by
  have hnil : IsNilpotent (maximalIdeal A) := by
    rw [← IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal A) bot_ne_top]
    exact IsArtinianRing.isNilpotent_jacobson_bot
  obtain ⟨t, ht0⟩ := hnil
  have ht : maximalIdeal A ^ t = ⊥ := by rwa [Ideal.zero_eq_bot] at ht0
  obtain ⟨x, hx0⟩ := exists_ne (0 : M)
  have hstep : ∀ k : ℕ, (∀ a ∈ maximalIdeal A ^ k, a • x = 0) →
      ∃ s : M, s ≠ 0 ∧ ∀ a ∈ maximalIdeal A, a • s = 0 := by
    intro k
    induction k with
    | zero =>
      intro h0
      exfalso
      have := h0 1 (by rw [pow_zero, Ideal.one_eq_top]; trivial)
      rw [one_smul] at this
      exact hx0 this
    | succ k ih =>
      intro hk1
      by_cases hk0 : ∀ a ∈ maximalIdeal A ^ k, a • x = 0
      · exact ih hk0
      · push Not at hk0
        obtain ⟨a, ha, hax⟩ := hk0
        refine ⟨a • x, hax, fun b hb => ?_⟩
        rw [← mul_smul]
        apply hk1 (b * a)
        rw [pow_succ']
        exact Ideal.mul_mem_mul hb ha
  exact hstep t (fun a ha => by rw [ht, Ideal.mem_bot] at ha; rw [ha, zero_smul])

theorem socle_lifting_of_ext_one_zero {A : Type u} [CommRing A] [IsLocalRing A]
    {F N X : ModuleCat.{u} A} (p : F →ₗ[A] N) (hp : Function.Surjective p)
    (hExt : Subsingleton (Abelian.Ext N X 1))
    (c : LinearMap.ker p) (hc : c ∉ (maximalIdeal A • (⊤ : Submodule A (LinearMap.ker p))))
    (s : X) (hs : ∀ a ∈ maximalIdeal A, a • s = 0) :
    ∃ φ : F →ₗ[A] X, φ c.1 = s := by
  let K := LinearMap.ker p
  let mK : Submodule A K := maximalIdeal A • ⊤
  let Q := K ⧸ mK
  have hQ_tor : Module.IsTorsionBySet A Q (maximalIdeal A) := by
    intro q a
    induction q using Submodule.Quotient.induction_on with
    | H x =>
      change Submodule.Quotient.mk (a.1 • x) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_smul a.2 Submodule.mem_top
  let : Module (ResidueField A) Q := hQ_tor.module
  have hsmul_mk : ∀ (a : A) (q : Q), (residue A a) • q = a • q := fun _ _ => rfl
  have hcQ : (Submodule.Quotient.mk c : Q) ≠ 0 := fun h0 =>
    hc ((Submodule.Quotient.mk_eq_zero mK).mp h0)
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
  let mulS : ResidueField A →ₗ[A] X :=
    (maximalIdeal A).liftQ (LinearMap.toSpanSingleton A X s) (by
      intro a ha
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
      exact hs a ha)
  let f : K →ₗ[A] X :=
    { toFun := fun x => mulS (l1 (Submodule.Quotient.mk x))
      map_add' := fun x y => by rw [Submodule.Quotient.mk_add, map_add, map_add]
      map_smul' := fun a x => by
        change mulS (l1 (a • (Submodule.Quotient.mk x : Q))) = a • mulS (l1 (Submodule.Quotient.mk x))
        rw [← hsmul_mk a (Submodule.Quotient.mk x), l1.map_smul]
        exact mulS.map_smul a _ }
  have hfc : f c = s := by
    change mulS (l1 (Submodule.Quotient.mk c)) = s
    rw [hl1]
    exact (Submodule.liftQ_apply (maximalIdeal A) (LinearMap.toSpanSingleton A X s) (1 : A)).trans
      (one_smul A s)
  have hSE := shortExact_ker_surj p hp
  obtain ⟨g, hg⟩ := ext_one_extend_of_subsingleton X hSE hExt (ModuleCat.ofHom f)
  refine ⟨g.hom, ?_⟩
  have hgx := congrArg (fun h : ModuleCat.of A K ⟶ X => h.hom c) hg
  simpa [hfc] using hgx

end Helpers

section TheoremJ_UniversalTachikawaAnnihilator

/-- **Theorem J1 (Exact Annihilator-in-Radical-Syzygy Inclusion)**.
Over ANY commutative local ring `(A, m, k)` (including EVERY 0-dimensional Gorenstein local ring!),
if `M` is an `A`-module with `soc(M) ≠ 0` and `Ext¹_A(M, M) = 0`, and `p : F → M` is ANY surjection
with kernel `K = ker p`, then
  `ann_A(M) • F ≤ m • K` (as submodules of `F`).
No `Ext(M, A)` hypothesis, no `dim soc(A) ≥ 2` hypothesis, no `Ext^{≥2}(M, M)` hypothesis! -/
theorem annihilator_smul_le_radical_ker_of_ext_one_self {A : Type u} [CommRing A] [IsLocalRing A]
    {F M : ModuleCat.{u} A} (p : F →ₗ[A] M) (hp : Function.Surjective p)
    (hsocM : ∃ s : M, s ≠ 0 ∧ ∀ a ∈ maximalIdeal A, a • s = 0)
    (hExt : Subsingleton (Abelian.Ext M M 1)) :
    Module.annihilator A M • (⊤ : Submodule A F) ≤ maximalIdeal A • LinearMap.ker p := by
  obtain ⟨s, hs_ne, hs_soc⟩ := hsocM
  intro v hv
  refine Submodule.smul_induction_on hv ?_ (fun x y hx hy => add_mem hx hy)
  intro b hb w _
  have hb_kill : ∀ x : M, b • x = 0 := Module.mem_annihilator.mp hb
  have hbw_ker : b • w ∈ LinearMap.ker p := by
    rw [LinearMap.mem_ker, map_smul]
    exact hb_kill (p w)
  let c : LinearMap.ker p := ⟨b • w, hbw_ker⟩
  have hc_rad : c ∈ (maximalIdeal A • (⊤ : Submodule A (LinearMap.ker p))) := by
    by_contra hnot
    obtain ⟨φ, hφ⟩ := socle_lifting_of_ext_one_zero p hp hExt c hnot s hs_soc
    have h0 : φ c.1 = 0 := by
      change φ (b • w) = 0
      rw [map_smul]
      exact hb_kill (φ w)
    exact hs_ne (hφ.symm.trans h0)
  have hmap : ∀ z : LinearMap.ker p,
      z ∈ (maximalIdeal A • (⊤ : Submodule A (LinearMap.ker p))) →
      z.1 ∈ maximalIdeal A • LinearMap.ker p := by
    intro z hz
    refine Submodule.smul_induction_on hz (fun a ha u _ => Submodule.smul_mem_smul ha u.2)
      (fun u v hu hv => add_mem hu hv)
  exact hmap c hc_rad

/-- **Theorem J2 (Higher Loewy-Layer Annihilator Bound)**:
Under the hypotheses of Theorem J1, if `p : (Fin r → A) → M` is surjective (`r > 0`) with
`ker p ≤ m^d • ⊤`, then `ann_A(M) ≤ m^(d + 1)`. -/
theorem annihilator_le_pow_succ_of_ker_le_pow {A : Type u} [CommRing A] [IsLocalRing A]
    {r d : ℕ} (hr : 0 < r) {M : ModuleCat.{u} A}
    (p : (Fin r → A) →ₗ[A] M) (hp : Function.Surjective p)
    (hker : LinearMap.ker p ≤ maximalIdeal A ^ d • (⊤ : Submodule A (Fin r → A)))
    (hsocM : ∃ s : M, s ≠ 0 ∧ ∀ a ∈ maximalIdeal A, a • s = 0)
    (hExt : Subsingleton (Abelian.Ext M M 1)) :
    Module.annihilator A M ≤ maximalIdeal A ^ (d + 1) := by
  have hJ1 := annihilator_smul_le_radical_ker_of_ext_one_self
    (F := ModuleCat.of A (Fin r → A)) p hp hsocM hExt
  have hle : Module.annihilator A M • (⊤ : Submodule A (Fin r → A)) ≤
      maximalIdeal A ^ (d + 1) • (⊤ : Submodule A (Fin r → A)) := by
    calc Module.annihilator A M • (⊤ : Submodule A (Fin r → A))
        ≤ maximalIdeal A • LinearMap.ker p := hJ1
      _ ≤ maximalIdeal A • (maximalIdeal A ^ d • (⊤ : Submodule A (Fin r → A))) :=
          Submodule.smul_mono le_rfl hker
      _ = (maximalIdeal A * maximalIdeal A ^ d) • (⊤ : Submodule A (Fin r → A)) :=
          (mul_smul _ _ _).symm
      _ = maximalIdeal A ^ (d + 1) • (⊤ : Submodule A (Fin r → A)) := by rw [pow_succ']
  intro b hb
  let j0 : Fin r := ⟨0, hr⟩
  let e0 : Fin r → A := Pi.single j0 (1 : A)
  have hmem : b • e0 ∈ maximalIdeal A ^ (d + 1) • (⊤ : Submodule A (Fin r → A)) :=
    hle (Submodule.smul_mem_smul hb Submodule.mem_top)
  have hcoord : ∀ v : Fin r → A, v ∈ maximalIdeal A ^ (d + 1) • (⊤ : Submodule A (Fin r → A)) →
      v j0 ∈ maximalIdeal A ^ (d + 1) := by
    intro v hv
    refine Submodule.smul_induction_on hv (fun a ha u _ => Ideal.mul_mem_right (u j0) _ ha)
      (fun u v hu hv => add_mem hu hv)
  have heq : (b • e0) j0 = b := by simp [e0]
  rw [← heq]
  exact hcoord (b • e0) hmem

/-- **Theorem J3 (Universal `ann(M) ≤ m²` for ALL Rigid Modules over ANY Artinian Local Ring)**:
Over ANY Artinian local ring `(A, m, k)` (including EVERY 0-dimensional Gorenstein local ring!),
every nonzero finitely generated rigid module (`Ext¹_A(M, M) = 0`) satisfies `ann_A(M) ≤ m²`.
In particular, NO nonzero finite rigid module can be killed by any element `x ∈ m \ m²`. -/
theorem annihilator_le_maximalIdeal_sq_of_ext_one_self_artinian {A : Type u} [CommRing A]
    [IsLocalRing A] [IsArtinianRing A]
    (M : ModuleCat.{u} A) [Module.Finite A M] [Nontrivial M]
    (hExt : Subsingleton (Abelian.Ext M M 1)) :
    Module.annihilator A M ≤ maximalIdeal A ^ 2 := by
  obtain ⟨r, p, hp_surj, hp_min⟩ := exists_minimal_free_cover (A := A) M
  have hr : 0 < r := by
    by_contra hr0
    have hrz : r = 0 := by omega
    subst hrz
    obtain ⟨x, y, hxy⟩ := exists_pair_ne M
    obtain ⟨u, rfl⟩ := hp_surj x
    obtain ⟨v, rfl⟩ := hp_surj y
    exact hxy (congrArg p (funext fun i => Fin.elim0 i))
  have hker1 : LinearMap.ker p ≤ maximalIdeal A ^ 1 • (⊤ : Submodule A (Fin r → A)) := by
    simpa [pow_one] using hp_min
  exact annihilator_le_pow_succ_of_ker_le_pow hr p hp_surj hker1
    (exists_nonzero_socle_of_artinian M) hExt

/-- **Corollary J4 (Unconditional `m • K = m² • F` for Square-Killed Rigid Modules,
including ALL 0-dimensional Gorenstein Rings)**:
Over ANY Artinian local ring `(A, m, k)`, if `M` is nonzero with `m² • M = 0` and
`Ext¹_A(M, M) = 0`, and `p : F → M` is surjective with `ker p ≤ m • ⊤`, then
  `m • ker p = m² • F` (exact equality, no `dim soc(A) ≥ 2` or `Ext(M, A)` hypothesis!). -/
theorem radical_ker_eq_maximalIdeal_sq_of_sq_killed_ext_one_self {A : Type u} [CommRing A]
    [IsLocalRing A] [IsArtinianRing A]
    {F M : ModuleCat.{u} A} [Nontrivial M]
    (p : F →ₗ[A] M) (hp : Function.Surjective p)
    (hmin : LinearMap.ker p ≤ maximalIdeal A • (⊤ : Submodule A F))
    (hM2 : maximalIdeal A ^ 2 ≤ Module.annihilator A M)
    (hExt : Subsingleton (Abelian.Ext M M 1)) :
    maximalIdeal A • LinearMap.ker p = maximalIdeal A ^ 2 • (⊤ : Submodule A F) := by
  apply le_antisymm
  · calc maximalIdeal A • LinearMap.ker p
        ≤ maximalIdeal A • (maximalIdeal A • (⊤ : Submodule A F)) :=
          Submodule.smul_mono le_rfl hmin
      _ = (maximalIdeal A * maximalIdeal A) • (⊤ : Submodule A F) := (mul_smul _ _ _).symm
      _ = maximalIdeal A ^ 2 • (⊤ : Submodule A F) := by rw [pow_two]
  · calc maximalIdeal A ^ 2 • (⊤ : Submodule A F)
        ≤ Module.annihilator A M • (⊤ : Submodule A F) := Submodule.smul_mono_left hM2
      _ ≤ maximalIdeal A • LinearMap.ker p :=
          annihilator_smul_le_radical_ker_of_ext_one_self p hp
            (exists_nonzero_socle_of_artinian M) hExt

end TheoremJ_UniversalTachikawaAnnihilator

end H1TachikawaAnnihilator
