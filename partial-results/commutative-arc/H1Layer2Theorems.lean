import Mathlib

open CategoryTheory CategoryTheory.Abelian IsLocalRing

namespace H1Layer2Theorems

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

theorem subsingleton_ext_of_retract {R : Type u} [Ring R] {Y K X : ModuleCat.{u} R}
    (ι : Y ⟶ K) (π : K ⟶ Y) (hsplit : ι ≫ π = 𝟙 Y) (n : ℕ)
    (hK : Subsingleton (Abelian.Ext K X n)) :
    Subsingleton (Abelian.Ext Y X n) := by
  refine subsingleton_of_forall_eq 0 fun α => ?_
  let β := (Abelian.Ext.mk₀ π).comp α (zero_add n)
  have hβ : β = 0 := Subsingleton.elim β 0
  have h1 : (Abelian.Ext.mk₀ ι).comp β (zero_add n) = 0 := by
    rw [hβ, Abelian.Ext.comp_zero]
  have h2 : (Abelian.Ext.mk₀ ι).comp β (zero_add n) = α := by
    dsimp only [β]
    rw [← Abelian.Ext.comp_assoc (Abelian.Ext.mk₀ ι) (Abelian.Ext.mk₀ π) α
          (zero_add 0) (zero_add n) (by omega),
        Abelian.Ext.mk₀_comp_mk₀, hsplit, Abelian.Ext.mk₀_id_comp]
  rw [← h2, h1]

end ExtHelpers

section TheoremC_ResidueSummand

/-- Over any commutative local ring `(A, m, k)` and any `A`-module `K`, if there exists
`c ∈ soc(K) \ mK`, then `k` is a direct summand (retract) of `K`. -/
theorem retract_residueField_of_socle_not_le_radical {A : Type u} [CommRing A] [IsLocalRing A]
    (K : ModuleCat.{u} A) (c : K) (hc_soc : ∀ a ∈ maximalIdeal A, a • c = 0)
    (hc_rad : c ∉ (maximalIdeal A • (⊤ : Submodule A K))) :
    ∃ (ι : ModuleCat.of A (ResidueField A) ⟶ K) (π : K ⟶ ModuleCat.of A (ResidueField A)),
      ι ≫ π = 𝟙 (ModuleCat.of A (ResidueField A)) := by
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
    hc_rad ((Submodule.Quotient.mk_eq_zero mK).mp h0)
  let bQ := Module.Free.chooseBasis (ResidueField A) Q
  have hrepr_ne : bQ.repr (Submodule.Quotient.mk c : Q) ≠ 0 := fun h =>
    hcQ (bQ.repr.injective (by simpa using h))
  obtain ⟨i₀, hi₀⟩ : ∃ i, bQ.repr (Submodule.Quotient.mk c : Q) i ≠ 0 := by
    by_contra h
    push Not at h
    exact hrepr_ne (Finsupp.ext h)
  let lk : Q →ₗ[ResidueField A] ResidueField A := bQ.coord i₀
  have hlk : lk (Submodule.Quotient.mk c) ≠ 0 := hi₀
  let ιk : ResidueField A →ₗ[A] K :=
    (maximalIdeal A).liftQ (LinearMap.toSpanSingleton A K c) (by
      intro a ha
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
      exact hc_soc a ha)
  let πk : K →ₗ[A] ResidueField A :=
    { toFun := fun x => (lk (Submodule.Quotient.mk c))⁻¹ * lk (Submodule.Quotient.mk x)
      map_add' := fun x y => by rw [Submodule.Quotient.mk_add, map_add, mul_add]
      map_smul' := fun a x => by
        change (lk (Submodule.Quotient.mk c))⁻¹ * lk (a • (Submodule.Quotient.mk x : Q)) =
          (residue A a) * ((lk (Submodule.Quotient.mk c))⁻¹ * lk (Submodule.Quotient.mk x))
        rw [← hsmul_mk a (Submodule.Quotient.mk x), lk.map_smul, smul_eq_mul]
        ring }
  refine ⟨ModuleCat.ofHom ιk, ModuleCat.ofHom πk, ?_⟩
  ext r
  induction r using Submodule.Quotient.induction_on with
  | H a =>
    change (lk (Submodule.Quotient.mk c))⁻¹ * lk (Submodule.Quotient.mk (a • c)) = residue A a
    have hsm : (Submodule.Quotient.mk (a • c) : Q) = (residue A a) • (Submodule.Quotient.mk c : Q) := rfl
    rw [hsm, lk.map_smul, smul_eq_mul]
    calc (lk (Submodule.Quotient.mk c))⁻¹ * (residue A a * lk (Submodule.Quotient.mk c))
        = residue A a * ((lk (Submodule.Quotient.mk c))⁻¹ * lk (Submodule.Quotient.mk c)) := by ring
      _ = residue A a * 1 := by rw [inv_mul_cancel₀ hlk]
      _ = residue A a := mul_one _

/-- Over an Artinian local ring `(A, m, k)`, `Ext¹_A(k, X) = 0` implies `Ext¹_A(M, X) = 0`
for every finitely generated `A`-module `M`. -/
theorem ext_one_vanishing_of_ext_one_residueField_artinian {A : Type u} [CommRing A]
    [IsLocalRing A] [IsArtinianRing A] (X : ModuleCat.{u} A)
    (hk : Subsingleton (Abelian.Ext (ModuleCat.of A (ResidueField A)) X 1))
    (M : ModuleCat.{u} A) [Module.Finite A M] :
    Subsingleton (Abelian.Ext M X 1) := by
  have hnil : IsNilpotent (maximalIdeal A) := by
    rw [← IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal A) bot_ne_top]
    exact IsArtinianRing.isNilpotent_jacobson_bot
  obtain ⟨n, hn0⟩ := hnil
  have hn : maximalIdeal A ^ n = ⊥ := by rwa [Ideal.zero_eq_bot] at hn0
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
      have hx : x ∈ (⊥ : Submodule A Y) := by rw [← hY, pow_zero, one_smul]; exact Submodule.mem_top
      have hy : y ∈ (⊥ : Submodule A Y) := by rw [← hY, pow_zero, one_smul]; exact Submodule.mem_top
      rw [(Submodule.mem_bot A).mp hx, (Submodule.mem_bot A).mp hy]
    have hzero : Limits.IsZero Y := by
      rw [Limits.IsZero.iff_id_eq_zero]; ext x; exact Subsingleton.elim _ _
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
        have hab : a * b ∈ maximalIdeal A ^ (d + 1) := by rw [pow_succ]; exact Ideal.mul_mem_mul ha hb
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
          (fun a u _ hu => Submodule.smul_mem _ (residue A a) hu) hx
      let b := Module.Free.chooseBasis (ResidueField A) (Y ⧸ S)
      have : Finite (Module.Free.ChooseBasisIndex (ResidueField A) (Y ⧸ S)) :=
        Module.Finite.finite_basis b
      let : Fintype (Module.Free.ChooseBasisIndex (ResidueField A) (Y ⧸ S)) := Fintype.ofFinite _
      let eK := b.equivFun
      let eA : (Y ⧸ S) ≃ₗ[A] (Module.Free.ChooseBasisIndex (ResidueField A) (Y ⧸ S) → ResidueField A) :=
        { toFun := eK
          invFun := eK.symm
          left_inv := eK.left_inv
          right_inv := eK.right_inv
          map_add' := eK.map_add'
          map_smul' := fun a q => by change eK ((residue A a) • q) = a • eK q; rw [eK.map_smul]; rfl }
      let nK := Fintype.card (Module.Free.ChooseBasisIndex (ResidueField A) (Y ⧸ S))
      let eTotal : (Y ⧸ S) ≃ₗ[A] (Fin nK → ResidueField A) :=
        eA.trans (LinearEquiv.funCongrLeft A (ResidueField A) (Fintype.equivFin _).symm)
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
                refine Fin.cases (by simp [i1]) (fun j' => by simp [i1]; exact (congrFun hf j').symm) j
              mono_f := (ModuleCat.mono_iff_injective _).mpr fun c₁ c₂ h => by
                simpa [i1] using congrFun h 0
              epi_g := (ModuleCat.epi_iff_surjective _).mpr fun g =>
                ⟨Fin.cases 0 g, by ext j; simp [p2]⟩ }
          exact subsingleton_ext_of_shortExact_source X hSEm 1 hk ihm
      let iso : ModuleCat.of A (Y ⧸ S) ≅ ModuleCat.of A (Fin nK → ResidueField A) := eTotal.toModuleIso
      exact subsingleton_ext_of_retract iso.hom iso.inv iso.hom_inv_id 1 (hFin nK)
    exact subsingleton_ext_of_shortExact_source X (shortExact_submodule S) 1 hS_ext hQ_ext

/-- **Theorem C1**: Over any Artinian local ring `(A, m, k)`, if a finitely generated module `N`
satisfies `Ext¹_A(k, A) = 0` and `Ext¹_A(k, N) = 0`, then `N` is FREE. -/
theorem free_of_ext_one_residueField_artinian {A : Type u} [CommRing A]
    [IsLocalRing A] [IsArtinianRing A]
    (N : ModuleCat.{u} A) [Module.Finite A N]
    (hkA : Subsingleton (Abelian.Ext (ModuleCat.of A (ResidueField A)) (ModuleCat.of A A) 1))
    (hkN : Subsingleton (Abelian.Ext (ModuleCat.of A (ResidueField A)) N 1)) :
    Module.Free A N := by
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
      obtain ⟨u, rfl⟩ := (IsLocalRing.notMem_maximalIdeal).mp ha_not_m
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
  have : Module.Projective A N := Module.Projective.of_split Φ ψ.hom (LinearMap.ext hretract)
  exact Module.free_of_flat_of_isLocalRing

/-- **Theorem C2**: Over any Artinian local ring `(A, m, k)`, if a finitely generated module `N`
has a free cover `p : A^r → N` whose kernel `K = ker p` satisfies `soc(K) ⊈ mK`, and
`Ext²_A(N, A) = 0`, `Ext²_A(N, N) = 0`, then `N` is FREE.
(Strictly generalizes `free_of_maximalIdeal_kills_syzygy_artinian`.) -/
theorem free_of_socle_not_le_radical_first_syzygy_artinian {A : Type u} [CommRing A]
    [IsLocalRing A] [IsArtinianRing A]
    {r : ℕ} (N : ModuleCat.{u} A) [Module.Finite A N]
    (p : (Fin r → A) →ₗ[A] N) (hp : Function.Surjective p)
    (c : LinearMap.ker p) (hc_soc : ∀ a ∈ maximalIdeal A, a • c = 0)
    (hc_rad : c ∉ (maximalIdeal A • (⊤ : Submodule A (LinearMap.ker p))))
    (hA2 : Subsingleton (Abelian.Ext N (ModuleCat.of A A) 2))
    (hN2 : Subsingleton (Abelian.Ext N N 2)) :
    Module.Free A N := by
  have hSE := shortExact_ker_surj (F := ModuleCat.of A (Fin r → A)) p hp
  have hKA1 := ext_succ_kernel_of_subsingleton (ModuleCat.of A A) hSE 0 hA2
  have hKN1 := ext_succ_kernel_of_subsingleton N hSE 0 hN2
  obtain ⟨ι, π, hsplit⟩ :=
    retract_residueField_of_socle_not_le_radical (ModuleCat.of A (LinearMap.ker p)) c hc_soc hc_rad
  have hkA := subsingleton_ext_of_retract ι π hsplit 1 hKA1
  have hkN := subsingleton_ext_of_retract ι π hsplit 1 hKN1
  exact free_of_ext_one_residueField_artinian N hkA hkN

end TheoremC_ResidueSummand

section TheoremD_SquareKilledSyzygy

/-- **Theorem D (Rigidity of next syzygy when `m² K = 0`)**.
Over any commutative local ring `(A, m, k)`, suppose `K` is an `A`-module with `m² · K = 0`
and `Ext¹_A(K, A) = 0`, and `q : (Fin m → A) →ₗ[A] K` is surjective with kernel `L = ker q`.
Then for every `a ∈ m²` and every basis index `j : Fin m`:
either `soc(A) ⊆ (a)A`, OR `a · e_j ∈ m · L`. -/
theorem socle_le_principal_or_mem_radical_syzygy {A : Type u} [CommRing A] [IsLocalRing A]
    {m : ℕ} {K : ModuleCat.{u} A} (hK2 : ∀ a ∈ maximalIdeal A ^ 2, ∀ x : K, a • x = 0)
    (q : (Fin m → A) →ₗ[A] K) (hq : Function.Surjective q)
    (hExt : Subsingleton (Abelian.Ext K (ModuleCat.of A A) 1))
    (a : A) (ha : a ∈ maximalIdeal A ^ 2) (j : Fin m) :
    (∀ s : A, (∀ b ∈ maximalIdeal A, b * s = 0) → s ∈ Ideal.span {a}) ∨
      (⟨Pi.single j a, by
        rw [LinearMap.mem_ker]
        have h1 : Pi.single j a = a • Pi.single j (1 : A) := by
          ext i; simp [Pi.single_apply]
        rw [h1, map_smul]
        exact hK2 a ha _⟩ : LinearMap.ker q) ∈
        (maximalIdeal A • (⊤ : Submodule A (LinearMap.ker q))) := by
  let c : LinearMap.ker q := ⟨Pi.single j a, by
    rw [LinearMap.mem_ker]
    have h1 : Pi.single j a = a • Pi.single j (1 : A) := by
      ext i; simp [Pi.single_apply]
    rw [h1, map_smul]
    exact hK2 a ha _⟩
  by_cases hmem : c ∈ (maximalIdeal A • (⊤ : Submodule A (LinearMap.ker q)))
  · exact Or.inr hmem
  · left
    intro s hs
    -- Apply unified socle lifting to c ∈ L \ mL
    let L := LinearMap.ker q
    let mL : Submodule A L := maximalIdeal A • ⊤
    let Q := L ⧸ mL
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
      hmem ((Submodule.Quotient.mk_eq_zero mL).mp h0)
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
        intro b hb
        rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul]
        exact hs b hb)
    let f : L →ₗ[A] A :=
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
    have hSE := shortExact_ker_surj (F := ModuleCat.of A (Fin m → A)) q hq
    obtain ⟨g, hg⟩ := ext_one_extend_of_subsingleton (ModuleCat.of A A) hSE hExt (ModuleCat.ofHom f)
    have hgc : g.hom c.1 = s := by
      have hgx := congrArg (fun h : ModuleCat.of A L ⟶ ModuleCat.of A A => h.hom c) hg
      simpa [hfc] using hgx
    have h1 : c.1 = a • Pi.single j (1 : A) := by
      ext i; simp [c, Pi.single_apply]
    rw [h1, map_smul, smul_eq_mul] at hgc
    rw [← hgc]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton a))

/-- **Corollary of Theorem D (`m · L = m² · G`)**:
Under the hypotheses of Theorem D, if `L ⊆ m · G` (minimal cover) and `m²` is generated by
elements `a ∈ m²` whose principal ideal `(a)A` does not contain `soc(A)` (e.g., any ring with
`m³ = 0` and `dim_k soc(A) ≥ 2`, or `k[x,y]/(xy, x⁴, y⁴)`), then `m · L = m² · G` as submodules of `G`. -/
theorem radical_syzygy_eq_maximalIdeal_sq_smul {A : Type u} [CommRing A] [IsLocalRing A]
    {m : ℕ} {K : ModuleCat.{u} A} (hK2 : ∀ a ∈ maximalIdeal A ^ 2, ∀ x : K, a • x = 0)
    (q : (Fin m → A) →ₗ[A] K) (hq : Function.Surjective q)
    (hmin : LinearMap.ker q ≤ maximalIdeal A • (⊤ : Submodule A (Fin m → A)))
    (hExt : Subsingleton (Abelian.Ext K (ModuleCat.of A A) 1))
    (S : Set A) (hS_sub : S ⊆ ((maximalIdeal A ^ 2 : Ideal A) : Set A))
    (hS_span : Ideal.span S = maximalIdeal A ^ 2)
    (hS_no_soc : ∀ a ∈ S, ∃ s : A, (∀ b ∈ maximalIdeal A, b * s = 0) ∧ s ∉ Ideal.span {a}) :
    maximalIdeal A • LinearMap.ker q = maximalIdeal A ^ 2 • (⊤ : Submodule A (Fin m → A)) := by
  apply le_antisymm
  · -- m · L ≤ m · (m · G) = m² · G
    calc maximalIdeal A • LinearMap.ker q
        ≤ maximalIdeal A • (maximalIdeal A • (⊤ : Submodule A (Fin m → A))) :=
          Submodule.smul_mono le_rfl hmin
      _ = (maximalIdeal A * maximalIdeal A) • (⊤ : Submodule A (Fin m → A)) :=
          (mul_smul _ _ _).symm
      _ = maximalIdeal A ^ 2 • (⊤ : Submodule A (Fin m → A)) := by rw [pow_two]
  · -- m² · G ≤ m · L
    intro v hv
    refine Submodule.smul_induction_on hv ?_ (fun x y hx hy => add_mem hx hy)
    intro r hr w _
    have hw : w = ∑ j : Fin m, w j • Pi.single j (1 : A) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    rw [hw, Finset.smul_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [smul_comm]
    refine Submodule.smul_mem _ (w j) ?_
    -- Show r • Pi.single j 1 ∈ m · L for r ∈ m² = Ideal.span S
    rw [← hS_span] at hr
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hr
    · intro a haS
      have ha : a ∈ maximalIdeal A ^ 2 := hS_sub haS
      have hor := socle_le_principal_or_mem_radical_syzygy hK2 q hq hExt a ha j
      have hmemL : (⟨Pi.single j a, by
          rw [LinearMap.mem_ker]
          have h1 : Pi.single j a = a • Pi.single j (1 : A) := by ext i; simp [Pi.single_apply]
          rw [h1, map_smul]; exact hK2 a ha _⟩ : LinearMap.ker q) ∈
          (maximalIdeal A • (⊤ : Submodule A (LinearMap.ker q))) := by
        rcases hor with hcov | hok
        · exfalso
          obtain ⟨s, hs_soc, hs_not⟩ := hS_no_soc a haS
          exact hs_not (hcov s hs_soc)
        · exact hok
      have h1 : a • Pi.single j (1 : A) = Pi.single j a := by ext i; simp [Pi.single_apply]
      rw [h1]
      -- Push membership in m • ⊤ (inside L) out to m • L (inside G)
      have hmap : ∀ z : LinearMap.ker q,
          z ∈ (maximalIdeal A • (⊤ : Submodule A (LinearMap.ker q))) →
          z.1 ∈ maximalIdeal A • LinearMap.ker q := by
        intro z hz
        refine Submodule.smul_induction_on hz (fun b hb u _ => ?_)
          (fun u v hu hv => add_mem hu hv)
        exact Submodule.smul_mem_smul hb u.2
      exact hmap _ hmemL
    · simp
    · intro x y _ _ hx hy
      rw [add_smul]
      exact add_mem hx hy
    · intro c x _ hx
      rw [smul_eq_mul, mul_smul]
      exact Submodule.smul_mem _ c hx

end TheoremD_SquareKilledSyzygy

end H1Layer2Theorems
