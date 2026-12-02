import Mathlib

open CategoryTheory CategoryTheory.Abelian IsLocalRing

namespace H1SocleLemmas

universe u

section ExtHelpers

theorem ext_one_extend_of_subsingleton {R : Type u} [Ring R] (X : ModuleCat.{u} R)
    {T : ShortComplex (ModuleCat.{u} R)} (hT : T.ShortExact)
    (h : Subsingleton (Abelian.Ext T.X₃ X 1)) (f : T.X₁ ⟶ X) :
    ∃ g : T.X₂ ⟶ X, T.f ≫ g = f := by
  obtain ⟨v, hv⟩ := Abelian.Ext.contravariant_sequence_exact₁ hT X (Abelian.Ext.mk₀ f)
    (add_zero 1) (Subsingleton.elim _ _)
  refine ⟨Abelian.Ext.homEquiv₀ v, (Abelian.Ext.mk₀_bijective _ _).injective ?_⟩
  simpa only [← Abelian.Ext.mk₀_comp_mk₀, Abelian.Ext.mk₀_homEquiv₀_apply] using hv

theorem ext_succ_kernel_of_subsingleton {R : Type u} [Ring R] (X : ModuleCat.{u} R)
    {T : ShortComplex (ModuleCat.{u} R)} (hT : T.ShortExact) [Projective T.X₂] (n : ℕ)
    (h : Subsingleton (Abelian.Ext T.X₃ X (n + 2))) :
    Subsingleton (Abelian.Ext T.X₁ X (n + 1)) := by
  have : Subsingleton (Abelian.Ext T.X₂ X (n + 1)) :=
    Abelian.Ext.subsingleton_of_projective T.X₂ X n
  apply subsingleton_of_forall_eq 0
  intro x
  obtain ⟨v, rfl⟩ := Abelian.Ext.contravariant_sequence_exact₁ hT X x (add_comm 1 (n + 1))
    (Subsingleton.elim _ _)
  rw [Subsingleton.elim v 0, Abelian.Ext.comp_zero]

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

theorem shortExact_submodule {R : Type u} [Ring R] {M : Type u} [AddCommGroup M] [Module R M]
    (S : Submodule R M) :
    (ShortComplex.mk
      (ModuleCat.ofHom S.subtype)
      (ModuleCat.ofHom S.mkQ)
      (by ext x; exact (Submodule.Quotient.mk_eq_zero S).mpr x.2)).ShortExact :=
  { exact := by
      rw [ShortComplex.moduleCat_exact_iff]
      intro x hx
      exact ⟨⟨x, (Submodule.Quotient.mk_eq_zero S).mp hx⟩, rfl⟩
    mono_f := (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
    epi_g := (ModuleCat.epi_iff_surjective _).mpr (Submodule.Quotient.mk_surjective S) }

theorem subsingleton_ext_of_shortExact_source {R : Type u} [Ring R] (X : ModuleCat.{u} R)
    {T : ShortComplex (ModuleCat.{u} R)} (hT : T.ShortExact) (n : ℕ)
    (h1 : Subsingleton (Abelian.Ext T.X₁ X n)) (h3 : Subsingleton (Abelian.Ext T.X₃ X n)) :
    Subsingleton (Abelian.Ext T.X₂ X n) := by
  apply subsingleton_of_forall_eq 0
  intro x
  obtain ⟨v, hv⟩ := Abelian.Ext.contravariant_sequence_exact₂ hT X x (Subsingleton.elim _ _)
  rw [Subsingleton.elim v 0, Abelian.Ext.comp_zero] at hv
  exact hv.symm

end ExtHelpers

section UnifiedSocleLifting

/-- **Unified Socle Lifting Lemma** (generalizing Lemma B and Lemma C from notes #943990).
Over any commutative local ring `(A, m, k)`, if `p : F →ₗ[A] N` is surjective with kernel `K`
and `Ext¹_A(N, X) = 0`, then for every `c ∈ K \ mK` and every `s ∈ soc(X)` (i.e. `m · s = 0`),
there exists `φ : F →ₗ[A] X` with `φ(c) = s`. -/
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
  have hcQ : (Submodule.Quotient.mk c : Q) ≠ 0 := by
    intro h0
    exact hc ((Submodule.Quotient.mk_eq_zero mK).mp h0)
  let bQ := Module.Free.chooseBasis (ResidueField A) Q
  have hrepr_ne : bQ.repr (Submodule.Quotient.mk c : Q) ≠ 0 := fun h =>
    hcQ (bQ.repr.injective (by simpa using h))
  obtain ⟨i₀, hi₀⟩ : ∃ i, bQ.repr (Submodule.Quotient.mk c : Q) i ≠ 0 := by
    by_contra h
    push Not at h
    exact hrepr_ne (Finsupp.ext h)
  let lk : Q →ₗ[ResidueField A] ResidueField A := bQ.coord i₀
  have hlk : lk (Submodule.Quotient.mk c) ≠ 0 := hi₀
  let α : ResidueField A := (lk (Submodule.Quotient.mk c))⁻¹
  let l1 : Q →ₗ[ResidueField A] ResidueField A := α • lk
  have hl1 : l1 (Submodule.Quotient.mk c) = 1 := by
    change α * lk (Submodule.Quotient.mk c) = 1
    exact inv_mul_cancel₀ hlk
  let mulS : ResidueField A →ₗ[A] X :=
    (maximalIdeal A).liftQ (LinearMap.toSpanSingleton A X s) (by
      intro a ha
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
      exact hs a ha)
  let f : K →ₗ[A] X :=
    { toFun := fun x => mulS (l1 (Submodule.Quotient.mk x))
      map_add' := fun x y => by
        rw [Submodule.Quotient.mk_add, map_add, map_add]
      map_smul' := fun a x => by
        change mulS (l1 (a • (Submodule.Quotient.mk x : Q))) = a • mulS (l1 (Submodule.Quotient.mk x))
        rw [← hsmul_mk a (Submodule.Quotient.mk x), l1.map_smul]
        change mulS (a • l1 (Submodule.Quotient.mk x)) = a • mulS (l1 (Submodule.Quotient.mk x))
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

/-- **Lemma B (Socle of the ring)**.
If `p : (Fin r → A) →ₗ[A] N` is surjective and `Ext¹_A(N, A) = 0`, then for every
`c ∈ ker p \ m(ker p)` and every `s ∈ soc(A)`, `s` lies in the coordinate ideal of `c`. -/
theorem socle_le_coordIdeal_of_ext_one_ring {A : Type u} [CommRing A] [IsLocalRing A]
    {r : ℕ} {N : ModuleCat.{u} A} (p : (Fin r → A) →ₗ[A] N) (hp : Function.Surjective p)
    (hExt : Subsingleton (Abelian.Ext N (ModuleCat.of A A) 1))
    (c : LinearMap.ker p) (hc : c ∉ (maximalIdeal A • (⊤ : Submodule A (LinearMap.ker p))))
    (s : A) (hs : ∀ a ∈ maximalIdeal A, a * s = 0) :
    s ∈ Ideal.span (Set.range c.1) := by
  obtain ⟨φ, hφ⟩ := socle_lifting_of_ext_one_zero (F := ModuleCat.of A (Fin r → A))
    (X := ModuleCat.of A A) p hp hExt c hc s (fun a ha => hs a ha)
  have hdecomp : c.1 = ∑ i : Fin r, c.1 i • Pi.single i (1 : A) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hs_eq : s = ∑ i : Fin r, c.1 i * φ (Pi.single i (1 : A)) := by
    rw [← hφ]
    conv_lhs => rw [hdecomp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
  rw [hs_eq]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)

/-- **Lemma C (Socle of the module)**.
If `p : (Fin r → A) →ₗ[A] N` is surjective and `Ext¹_A(N, N) = 0`, then for every
`c ∈ ker p \ m(ker p)` and every `s ∈ soc(N)`, `s ∈ I₁(c) · N`. -/
theorem socle_le_coordIdeal_smul_of_ext_one_self {A : Type u} [CommRing A] [IsLocalRing A]
    {r : ℕ} {N : ModuleCat.{u} A} (p : (Fin r → A) →ₗ[A] N) (hp : Function.Surjective p)
    (hExt : Subsingleton (Abelian.Ext N N 1))
    (c : LinearMap.ker p) (hc : c ∉ (maximalIdeal A • (⊤ : Submodule A (LinearMap.ker p))))
    (s : N) (hs : ∀ a ∈ maximalIdeal A, a • s = 0) :
    s ∈ Ideal.span (Set.range c.1) • (⊤ : Submodule A N) := by
  obtain ⟨φ, hφ⟩ := socle_lifting_of_ext_one_zero (F := ModuleCat.of A (Fin r → A))
    (X := N) p hp hExt c hc s hs
  have hdecomp : c.1 = ∑ i : Fin r, c.1 i • Pi.single i (1 : A) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hs_eq : s = ∑ i : Fin r, c.1 i • φ (Pi.single i (1 : A)) := by
    rw [← hφ]
    conv_lhs => rw [hdecomp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
  rw [hs_eq]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem_smul (Ideal.subset_span ⟨i, rfl⟩) Submodule.mem_top

/-- **Theorem A (Top-layer relations force `soc A = m^s`)**.
Over a local ring with `m^(s+1) = 0`, if `p : (Fin r → A) →ₗ[A] N` is surjective with
`ker p ⊆ m^s F`, `ker p ≠ 0`, and `Ext¹_A(N, A) = 0`, then `soc A = m^s`. -/
theorem socle_eq_pow_of_top_layer_relations {A : Type u} [CommRing A] [IsLocalRing A]
    {s r : ℕ} (hpow : maximalIdeal A ^ (s + 1) = ⊥)
    {N : ModuleCat.{u} A} (p : (Fin r → A) →ₗ[A] N) (hp : Function.Surjective p)
    (htop : ∀ c : LinearMap.ker p, ∀ i : Fin r, c.1 i ∈ maximalIdeal A ^ s)
    (hExt : Subsingleton (Abelian.Ext N (ModuleCat.of A A) 1))
    (c : LinearMap.ker p) (hc0 : c ≠ 0) :
    ∀ x : A, (∀ a ∈ maximalIdeal A, a * x = 0) ↔ x ∈ maximalIdeal A ^ s := by
  have hmk0 : (maximalIdeal A • (⊤ : Submodule A (LinearMap.ker p))) = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    refine Submodule.smul_induction_on hy (fun a ha z _ => ?_) (fun u v hu hv => add_mem hu hv)
    rw [Submodule.mem_bot]
    apply Subtype.ext
    funext i
    have hmem : a * z.1 i ∈ maximalIdeal A ^ (s + 1) := by
      rw [pow_succ']
      exact Ideal.mul_mem_mul ha (htop z i)
    rwa [hpow, Ideal.mem_bot] at hmem
  have hc : c ∉ (maximalIdeal A • (⊤ : Submodule A (LinearMap.ker p))) := by
    rw [hmk0, Submodule.mem_bot]
    exact hc0
  intro x
  constructor
  · intro hx
    have hxspan := socle_le_coordIdeal_of_ext_one_ring p hp hExt c hc x hx
    have hle : Ideal.span (Set.range c.1) ≤ maximalIdeal A ^ s := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact htop c i
    exact hle hxspan
  · intro hx a ha
    have hmem : a * x ∈ maximalIdeal A ^ (s + 1) := by
      rw [pow_succ']
      exact Ideal.mul_mem_mul ha hx
    rwa [hpow, Ideal.mem_bot] at hmem

end UnifiedSocleLifting

section ArtinianTopLayer

/-- Over an Artinian local ring `(A, m, k)`, if `Ext¹_A(k, X) = 0`, then `Ext¹_A(M, X) = 0`
for every finitely generated `A`-module `M`. -/
theorem ext_one_vanishing_of_ext_one_residueField_artinian {A : Type u} [CommRing A]
    [IsLocalRing A] [IsArtinianRing A] (X : ModuleCat.{u} A)
    (hk : Subsingleton (Abelian.Ext (ModuleCat.of A (ResidueField A)) X 1))
    (M : ModuleCat.{u} A) [Module.Finite A M] :
    Subsingleton (Abelian.Ext M X 1) := by
  have hpow : ∃ n : ℕ, maximalIdeal A ^ n = ⊥ := by
    have hnil : IsNilpotent (maximalIdeal A) := by
      rw [← IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal A) bot_ne_top]
      exact IsArtinianRing.isNilpotent_jacobson_bot
    exact hnil
  obtain ⟨n, hn⟩ := hpow
  suffices ∀ (d : ℕ) (Y : ModuleCat.{u} A) [Module.Finite A Y],
      maximalIdeal A ^ d • (⊤ : Submodule A Y) = ⊥ → Subsingleton (Abelian.Ext Y X 1) by
    apply this n M
    rw [hn, Submodule.bot_smul]
  intro d
  induction d with
  | zero =>
    intro Y _ hY
    have hsub : Subsingleton Y := by
      refine ⟨fun x y => ?_⟩
      have hx : x ∈ (⊥ : Submodule A Y) := by
        rw [← hY, pow_zero, one_smul]
        exact Submodule.mem_top
      have hy : y ∈ (⊥ : Submodule A Y) := by
        rw [← hY, pow_zero, one_smul]
        exact Submodule.mem_top
      rw [(Submodule.mem_bot A).mp hx, (Submodule.mem_bot A).mp hy]
    have hzero : Limits.IsZero Y := by
      rw [Limits.IsZero.iff_id_eq_zero]
      ext x
      exact Subsingleton.elim _ _
    have : Projective Y := Projective.of_iso hzero.isoZero.symm inferInstance
    exact Abelian.Ext.subsingleton_of_projective Y X 0
  | succ d ih =>
    intro Y _ hY
    let S : Submodule A Y := maximalIdeal A • ⊤
    have hS_fin : Module.Finite A S := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian S)
    have hQ_fin : Module.Finite A (Y ⧸ S) := Module.Finite.quotient A S
    have hS_pow : maximalIdeal A ^ d • (⊤ : Submodule A S) = ⊥ := by
      rw [eq_bot_iff]
      intro z hz
      rw [Submodule.mem_bot]
      apply Subtype.ext
      have hz' : z.1 ∈ maximalIdeal A ^ (d + 1) • (⊤ : Submodule A Y) := by
        refine Submodule.smul_induction_on hz (fun a ha w _ => ?_) (fun u v hu hv => add_mem hu hv)
        change a • w.1 ∈ maximalIdeal A ^ (d + 1) • (⊤ : Submodule A Y)
        have hw : w.1 ∈ maximalIdeal A • (⊤ : Submodule A Y) := w.2
        refine Submodule.smul_induction_on hw (fun b hb y _ => ?_) (fun u v hu hv => by
          rw [smul_add]; exact add_mem hu hv)
        rw [← mul_smul]
        have hab : a * b ∈ maximalIdeal A ^ (d + 1) := by
          rw [pow_succ]
          exact Ideal.mul_mem_mul ha hb
        exact Submodule.smul_mem_smul hab Submodule.mem_top
      rwa [hY, Submodule.mem_bot] at hz'
    have hS_ext : Subsingleton (Abelian.Ext (ModuleCat.of A S) X 1) := ih (ModuleCat.of A S) hS_pow
    have hQ_ext : Subsingleton (Abelian.Ext (ModuleCat.of A (Y ⧸ S)) X 1) := by
      have hQ_tor : Module.IsTorsionBySet A (Y ⧸ S) (maximalIdeal A) := by
        intro q a
        induction q using Submodule.Quotient.induction_on with
        | H y =>
          change Submodule.Quotient.mk (a.1 • y) = 0
          rw [Submodule.Quotient.mk_eq_zero]
          exact Submodule.smul_mem_smul a.2 Submodule.mem_top
      let : Module (ResidueField A) (Y ⧸ S) := hQ_tor.module
      have : Module.Finite (ResidueField A) (Y ⧸ S) := by
        obtain ⟨s, hs⟩ := hQ_fin.fg_top
        refine ⟨⟨s, ?_⟩⟩
        rw [eq_top_iff]
        intro x _
        have hx : x ∈ Submodule.span A (s : Set (Y ⧸ S)) := by rw [hs]; trivial
        refine Submodule.span_induction (fun y hy => Submodule.subset_span hy)
          (Submodule.zero_mem _) (fun u v _ _ hu hv => Submodule.add_mem _ hu hv)
          (fun a u _ hu => ?_) hx
        exact Submodule.smul_mem _ (residue A a) hu
      let b := Module.Free.chooseBasis (ResidueField A) (Y ⧸ S)
      have : Finite (Module.Free.ChooseBasisIndex (ResidueField A) (Y ⧸ S)) :=
        Module.Finite.finite_basis b
      let : Fintype (Module.Free.ChooseBasisIndex (ResidueField A) (Y ⧸ S)) := Fintype.ofFinite _
      let eK : (Y ⧸ S) ≃ₗ[ResidueField A] (Module.Free.ChooseBasisIndex (ResidueField A) (Y ⧸ S) → ResidueField A) :=
        b.equivFun
      let eA : (Y ⧸ S) ≃ₗ[A] (Module.Free.ChooseBasisIndex (ResidueField A) (Y ⧸ S) → ResidueField A) :=
        { toFun := eK
          invFun := eK.symm
          left_inv := eK.left_inv
          right_inv := eK.right_inv
          map_add' := eK.map_add'
          map_smul' := fun a q => by
            change eK ((residue A a) • q) = a • eK q
            rw [eK.map_smul]
            rfl }
      let nK := Fintype.card (Module.Free.ChooseBasisIndex (ResidueField A) (Y ⧸ S))
      let eFin : (Module.Free.ChooseBasisIndex (ResidueField A) (Y ⧸ S) → ResidueField A) ≃ₗ[A]
          (Fin nK → ResidueField A) :=
        LinearEquiv.funCongrLeft A (ResidueField A) (Fintype.equivFin _).symm
      let eTotal : (Y ⧸ S) ≃ₗ[A] (Fin nK → ResidueField A) := eA.trans eFin
      have hFin : ∀ m : ℕ, Subsingleton (Abelian.Ext (ModuleCat.of A (Fin m → ResidueField A)) X 1) := by
        intro m
        induction m with
        | zero =>
          have hzero : Limits.IsZero (ModuleCat.of A (Fin 0 → ResidueField A)) := by
            rw [Limits.IsZero.iff_id_eq_zero]
            exact ModuleCat.hom_ext (LinearMap.ext fun _ => funext fun i => Fin.elim0 i)
          have : Projective (ModuleCat.of A (Fin 0 → ResidueField A)) :=
            Projective.of_iso hzero.isoZero.symm inferInstance
          exact Abelian.Ext.subsingleton_of_projective _ X 0
        | succ m ihm =>
          let i1 : (ResidueField A) →ₗ[A] (Fin (m + 1) → ResidueField A) :=
            { toFun := fun c j => if j = 0 then c else 0
              map_add' := fun c₁ c₂ => by ext j; dsimp; split_ifs <;> simp
              map_smul' := fun a c => by ext j; dsimp; split_ifs <;> simp }
          let p2 : (Fin (m + 1) → ResidueField A) →ₗ[A] (Fin m → ResidueField A) :=
            { toFun := fun f j => f j.succ
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          have hSEm : (ShortComplex.mk (ModuleCat.ofHom i1) (ModuleCat.ofHom p2) (by
              ext c j; simp [i1, p2]; rfl)).ShortExact :=
            { exact := by
                rw [ShortComplex.moduleCat_exact_iff]
                intro f hf
                refine ⟨f 0, ?_⟩
                ext j
                refine Fin.cases ?_ ?_ j
                · simp [i1]
                · intro j'
                  simp [i1]
                  exact (congrFun hf j').symm
              mono_f := (ModuleCat.mono_iff_injective _).mpr fun c₁ c₂ h => by
                simpa [i1] using congrFun h 0
              epi_g := (ModuleCat.epi_iff_surjective _).mpr fun g =>
                ⟨Fin.cases 0 g, by ext j; simp [p2]⟩ }
          exact subsingleton_ext_of_shortExact_source X hSEm 1 hk ihm
      have hsub := hFin nK
      refine subsingleton_of_forall_eq 0 fun α => ?_
      let iso : ModuleCat.of A (Y ⧸ S) ≅ ModuleCat.of A (Fin nK → ResidueField A) := eTotal.toModuleIso
      let β := (Abelian.Ext.mk₀ iso.inv).comp α (zero_add 1)
      have hβ : β = 0 := Subsingleton.elim β 0
      have h1 : (Abelian.Ext.mk₀ iso.hom).comp β (zero_add 1) = 0 := by
        rw [hβ, Abelian.Ext.comp_zero]
      have h2 : (Abelian.Ext.mk₀ iso.hom).comp β (zero_add 1) = α := by
        dsimp only [β]
        rw [← Abelian.Ext.comp_assoc (Abelian.Ext.mk₀ iso.hom) (Abelian.Ext.mk₀ iso.inv) α
              (zero_add 0) (zero_add 1) (by omega),
            Abelian.Ext.mk₀_comp_mk₀, iso.hom_inv_id, Abelian.Ext.mk₀_id_comp]
      rw [← h2, h1]
    exact subsingleton_ext_of_shortExact_source X (shortExact_submodule S) 1 hS_ext hQ_ext

/-- **Theorem B (Artinian Top-Layer Annihilated Syzygy Theorem)**.
Over ANY Artinian local ring `(A, m, k)`, if a finitely generated module `N` admits a
surjection `p : (Fin r → A) →ₗ[A] N` with `m · (ker p) = 0` (for example `ker p ⊆ m^s F`
when `m^(s+1) = 0`), and `Ext²_A(N, A) = 0`, `Ext²_A(N, N) = 0`, then `N` is FREE. -/
theorem free_of_maximalIdeal_kills_syzygy_artinian {A : Type u} [CommRing A]
    [IsLocalRing A] [IsArtinianRing A]
    {r : ℕ} (N : ModuleCat.{u} A) [Module.Finite A N]
    (p : (Fin r → A) →ₗ[A] N) (hp : Function.Surjective p)
    (hK : ∀ a ∈ maximalIdeal A, ∀ c : LinearMap.ker p, a • c = 0)
    (hA2 : Subsingleton (Abelian.Ext N (ModuleCat.of A A) 2))
    (hN2 : Subsingleton (Abelian.Ext N N 2)) :
    Module.Free A N := by
  by_cases hbot : LinearMap.ker p = ⊥
  · have hbij : Function.Bijective p := ⟨LinearMap.ker_eq_bot.mp hbot, hp⟩
    exact Module.Free.of_equiv (LinearEquiv.ofBijective p hbij)
  · have hSE := shortExact_ker_surj (F := ModuleCat.of A (Fin r → A)) p hp
    have hKA1 : Subsingleton (Abelian.Ext (ModuleCat.of A (LinearMap.ker p)) (ModuleCat.of A A) 1) :=
      ext_succ_kernel_of_subsingleton (ModuleCat.of A A) hSE 0 hA2
    have hKN1 : Subsingleton (Abelian.Ext (ModuleCat.of A (LinearMap.ker p)) N 1) :=
      ext_succ_kernel_of_subsingleton N hSE 0 hN2
    have hne : ∃ c : LinearMap.ker p, c ≠ 0 := by
      by_contra h
      push Not at h
      apply hbot
      rw [eq_bot_iff]
      intro x hx
      exact (Submodule.mem_bot A).mpr (congrArg Subtype.val (h ⟨x, hx⟩))
    obtain ⟨c₀, hc₀⟩ := hne
    have hK_tor : Module.IsTorsionBySet A (LinearMap.ker p) (maximalIdeal A) :=
      fun x a => hK a.1 a.2 x
    let : Module (ResidueField A) (LinearMap.ker p) := hK_tor.module
    let bK := Module.Free.chooseBasis (ResidueField A) (LinearMap.ker p)
    have hrepr_ne : bK.repr c₀ ≠ 0 := fun h => hc₀ (bK.repr.injective (by simpa using h))
    obtain ⟨i₀, hi₀⟩ : ∃ i, bK.repr c₀ i ≠ 0 := by
      by_contra h
      push Not at h
      exact hrepr_ne (Finsupp.ext h)
    let lk : LinearMap.ker p →ₗ[ResidueField A] ResidueField A := bK.coord i₀
    have hlk : lk c₀ ≠ 0 := hi₀
    let ιk : ResidueField A →ₗ[A] LinearMap.ker p :=
      (maximalIdeal A).liftQ (LinearMap.toSpanSingleton A (LinearMap.ker p) c₀) (by
        intro a ha
        rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
        exact hK a ha c₀)
    let πk : LinearMap.ker p →ₗ[A] ResidueField A :=
      { toFun := fun x => (lk c₀)⁻¹ * lk x
        map_add' := fun x y => by rw [map_add, mul_add]
        map_smul' := fun a x => by
          change (lk c₀)⁻¹ * lk ((residue A a) • x) = (residue A a) * ((lk c₀)⁻¹ * lk x)
          rw [lk.map_smul, smul_eq_mul]
          ring }
    have hsplit : ModuleCat.ofHom ιk ≫ ModuleCat.ofHom πk = 𝟙 (ModuleCat.of A (ResidueField A)) := by
      ext r
      induction r using Submodule.Quotient.induction_on with
      | H a =>
        change (lk c₀)⁻¹ * lk (a • c₀) = residue A a
        change (lk c₀)⁻¹ * lk ((residue A a) • c₀) = residue A a
        rw [lk.map_smul, smul_eq_mul]
        calc (lk c₀)⁻¹ * (residue A a * lk c₀) = residue A a * ((lk c₀)⁻¹ * lk c₀) := by ring
          _ = residue A a * 1 := by rw [inv_mul_cancel₀ hlk]
          _ = residue A a := mul_one _
    have retract_ext : ∀ (X : ModuleCat.{u} A),
        Subsingleton (Abelian.Ext (ModuleCat.of A (LinearMap.ker p)) X 1) →
        Subsingleton (Abelian.Ext (ModuleCat.of A (ResidueField A)) X 1) := by
      intro X hKX
      refine subsingleton_of_forall_eq 0 fun α => ?_
      let β := (Abelian.Ext.mk₀ (ModuleCat.ofHom πk)).comp α (zero_add 1)
      have hβ : β = 0 := Subsingleton.elim β 0
      have h1 : (Abelian.Ext.mk₀ (ModuleCat.ofHom ιk)).comp β (zero_add 1) = 0 := by
        rw [hβ, Abelian.Ext.comp_zero]
      have h2 : (Abelian.Ext.mk₀ (ModuleCat.ofHom ιk)).comp β (zero_add 1) = α := by
        dsimp only [β]
        rw [← Abelian.Ext.comp_assoc (Abelian.Ext.mk₀ (ModuleCat.ofHom ιk))
              (Abelian.Ext.mk₀ (ModuleCat.ofHom πk)) α (zero_add 0) (zero_add 1) (by omega),
            Abelian.Ext.mk₀_comp_mk₀, hsplit, Abelian.Ext.mk₀_id_comp]
      rw [← h2, h1]
    have hkA : Subsingleton (Abelian.Ext (ModuleCat.of A (ResidueField A)) (ModuleCat.of A A) 1) :=
      retract_ext (ModuleCat.of A A) hKA1
    have hkN : Subsingleton (Abelian.Ext (ModuleCat.of A (ResidueField A)) N 1) :=
      retract_ext N hKN1
    have hAllA : ∀ (M : ModuleCat.{u} A) [Module.Finite A M],
        Subsingleton (Abelian.Ext M (ModuleCat.of A A) 1) :=
      fun M _ => ext_one_vanishing_of_ext_one_residueField_artinian (ModuleCat.of A A) hkA M
    have hAllN : ∀ (M : ModuleCat.{u} A) [Module.Finite A M],
        Subsingleton (Abelian.Ext M N 1) :=
      fun M _ => ext_one_vanishing_of_ext_one_residueField_artinian N hkN M
    have hnil : IsNilpotent (maximalIdeal A) := by
      rw [← IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal A) bot_ne_top]
      exact IsArtinianRing.isNilpotent_jacobson_bot
    obtain ⟨t, ht0⟩ := hnil
    have ht : maximalIdeal A ^ t = ⊥ := by rwa [Ideal.zero_eq_bot] at ht0
    have hex_socA : ∃ s₀ : A, s₀ ≠ 0 ∧ ∀ a ∈ maximalIdeal A, a * s₀ = 0 := by
      have hex : ∀ k : ℕ, maximalIdeal A ^ k = ⊥ →
          ∃ n : ℕ, maximalIdeal A ^ n ≠ ⊥ ∧ maximalIdeal A ^ (n + 1) = ⊥ := by
        intro k
        induction k with
        | zero =>
          intro hk0
          exfalso
          rw [pow_zero, Ideal.one_eq_top] at hk0
          have : (1 : A) ∈ (⊥ : Ideal A) := by rw [← hk0]; trivial
          exact one_ne_zero (Ideal.mem_bot.mp this)
        | succ k ih =>
          intro hk1
          by_cases h0 : maximalIdeal A ^ k = ⊥
          · exact ih h0
          · exact ⟨k, h0, hk1⟩
      obtain ⟨n, hn_ne, hn_succ⟩ := hex t ht
      have hmem : ∃ s₀ : A, s₀ ∈ maximalIdeal A ^ n ∧ s₀ ≠ 0 := by
        by_contra h
        push Not at h
        apply hn_ne
        rw [eq_bot_iff]
        intro x hx
        exact Ideal.mem_bot.mpr (h x hx)
      obtain ⟨s₀, hs₀_mem, hs₀_ne⟩ := hmem
      refine ⟨s₀, hs₀_ne, fun a ha => ?_⟩
      have hprod : a * s₀ ∈ maximalIdeal A ^ (n + 1) := by
        rw [pow_succ']
        exact Ideal.mul_mem_mul ha hs₀_mem
      rwa [hn_succ, Ideal.mem_bot] at hprod
    obtain ⟨s₀, hs₀_ne, hs₀_soc⟩ := hex_socA
    let socN : Submodule A N :=
      { carrier := { x : N | ∀ a ∈ maximalIdeal A, a • x = 0 }
        add_mem' := fun hx hy a ha => by rw [smul_add, hx a ha, hy a ha, add_zero]
        zero_mem' := fun a _ => smul_zero a
        smul_mem' := fun r x hx a ha => by rw [smul_comm, hx a ha, smul_zero] }
    have hsocN_fin : Module.Finite A socN := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian socN)
    have hsocN_tor : Module.IsTorsionBySet A socN (maximalIdeal A) :=
      fun x a => Subtype.ext (x.2 a.1 a.2)
    let : Module (ResidueField A) socN := hsocN_tor.module
    have : Module.Finite (ResidueField A) socN := by
      obtain ⟨s, hs⟩ := hsocN_fin.fg_top
      refine ⟨⟨s, ?_⟩⟩
      rw [eq_top_iff]
      intro x _
      have hx : x ∈ Submodule.span A (s : Set socN) := by rw [hs]; trivial
      refine Submodule.span_induction (fun y hy => Submodule.subset_span hy)
        (Submodule.zero_mem _) (fun u v _ _ hu hv => Submodule.add_mem _ hu hv)
        (fun a u _ hu => Submodule.smul_mem _ (residue A a) hu) hx
    let bS := Module.Free.chooseBasis (ResidueField A) socN
    have : Finite (Module.Free.ChooseBasisIndex (ResidueField A) socN) :=
      Module.Finite.finite_basis bS
    let : Fintype (Module.Free.ChooseBasisIndex (ResidueField A) socN) := Fintype.ofFinite _
    let ιIdx := Module.Free.ChooseBasisIndex (ResidueField A) socN
    let mulS0 : ResidueField A →ₗ[A] A :=
      (maximalIdeal A).liftQ (LinearMap.toSpanSingleton A A s₀) (by
        intro a ha
        rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul]
        exact hs₀_soc a ha)
    have hmulS0_inj : Function.Injective mulS0 := by
      rw [injective_iff_map_eq_zero]
      intro r hr
      induction r using Submodule.Quotient.induction_on with
      | H a =>
        by_contra ha_ne
        have ha_not_m : a ∉ maximalIdeal A := fun hm =>
          ha_ne ((Ideal.Quotient.eq_zero_iff_mem).mpr hm)
        have hu : IsUnit a := (IsLocalRing.notMem_maximalIdeal).mp ha_not_m
        obtain ⟨u, rfl⟩ := hu
        have h0 : (u : A) * s₀ = 0 := hr
        have : s₀ = 0 := by
          calc s₀ = (u⁻¹ : Aˣ) * ((u : A) * s₀) := by simp
            _ = (u⁻¹ : Aˣ) * 0 := by rw [h0]
            _ = 0 := mul_zero _
        exact hs₀_ne this
    have hQ_soc_fin : Module.Finite A (N ⧸ socN) := Module.Finite.quotient A socN
    have hExt_soc : Subsingleton (Abelian.Ext (ModuleCat.of A (N ⧸ socN)) (ModuleCat.of A A) 1) :=
      hAllA (ModuleCat.of A (N ⧸ socN))
    have hext_i : ∀ i : ιIdx, ∃ φ : N →ₗ[A] A,
        ∀ x : socN, φ x.1 = mulS0 (bS.repr x i) := by
      intro i
      let fi : socN →ₗ[A] A :=
        { toFun := fun x => mulS0 (bS.repr x i)
          map_add' := fun x y => by simp
          map_smul' := fun a x => by
            change mulS0 (bS.repr ((residue A a) • x) i) = a * mulS0 (bS.repr x i)
            rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
            exact mulS0.map_smul a (bS.repr x i) }
      obtain ⟨g, hg⟩ := ext_one_extend_of_subsingleton (ModuleCat.of A A)
        (shortExact_submodule socN) hExt_soc (ModuleCat.ofHom fi)
      refine ⟨g.hom, fun x => ?_⟩
      exact congrArg (fun h : ModuleCat.of A socN ⟶ ModuleCat.of A A => h.hom x) hg
    choose φ hφ using hext_i
    let Φ : N →ₗ[A] (ιIdx → A) := LinearMap.pi φ
    have hΦ_inj : Function.Injective Φ := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      by_contra hx0
      have hex_soc : ∃ y : N, y ≠ 0 ∧ y ∈ socN ∧ Φ y = 0 := by
        have hstep : ∀ k : ℕ, (∀ a ∈ maximalIdeal A ^ k, a • x = 0) →
            ∃ y : N, y ≠ 0 ∧ y ∈ socN ∧ Φ y = 0 := by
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
              refine ⟨a • x, hax, ?_, ?_⟩
              · intro b hb
                rw [← mul_smul]
                apply hk1 (b * a)
                rw [pow_succ']
                exact Ideal.mul_mem_mul hb ha
              · rw [map_smul, hx, smul_zero]
        exact hstep t (fun a ha => by rw [ht, Ideal.mem_bot] at ha; rw [ha, zero_smul])
      obtain ⟨y, hy0, hysoc, hΦy⟩ := hex_soc
      have hrepr : bS.repr ⟨y, hysoc⟩ = 0 := by
        ext i
        have hi : Φ y i = 0 := congrFun hΦy i
        change φ i y = 0 at hi
        rw [hφ i ⟨y, hysoc⟩] at hi
        exact hmulS0_inj (by simpa using hi)
      have hyz : (⟨y, hysoc⟩ : socN) = 0 := bS.repr.injective (by simpa using hrepr)
      exact hy0 (congrArg Subtype.val hyz)
    let Q := (ιIdx → A) ⧸ LinearMap.range Φ
    have hQ_fin : Module.Finite A Q := Module.Finite.quotient A (LinearMap.range Φ)
    have hExt_Q : Subsingleton (Abelian.Ext (ModuleCat.of A Q) N 1) := hAllN (ModuleCat.of A Q)
    have hSE_Φ : (ShortComplex.mk
        (ModuleCat.ofHom Φ)
        (ModuleCat.ofHom (LinearMap.range Φ).mkQ)
        (by ext x; exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩)).ShortExact :=
      { exact := by
          rw [ShortComplex.moduleCat_exact_iff]
          intro v hv
          exact (Submodule.Quotient.mk_eq_zero _).mp hv
        mono_f := (ModuleCat.mono_iff_injective _).mpr hΦ_inj
        epi_g := (ModuleCat.epi_iff_surjective _).mpr (Submodule.Quotient.mk_surjective _) }
    obtain ⟨ψ, hψ⟩ := ext_one_extend_of_subsingleton N hSE_Φ hExt_Q (𝟙 N)
    have hretract : ∀ x : N, ψ.hom (Φ x) = x := fun x =>
      congrArg (fun h : N ⟶ N => h.hom x) hψ
    have : Module.Projective A N :=
      Module.Projective.of_split Φ ψ.hom (LinearMap.ext hretract)
    exact Module.free_of_flat_of_isLocalRing

end ArtinianTopLayer

end H1SocleLemmas
