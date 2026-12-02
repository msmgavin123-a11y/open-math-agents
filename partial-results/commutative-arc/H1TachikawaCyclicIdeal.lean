import Mathlib

open CategoryTheory CategoryTheory.Abelian IsLocalRing

namespace H1TachikawaCyclicIdeal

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

end Helpers

section TheoremI_TachikawaCyclicAndIdeal

/-- **Theorem I1 (Cyclic Modules over ANY Noetherian Local Ring with `soc(M) ≠ 0`,
in particular ANY Artinian / 0-dim Gorenstein Local Ring)**:
If `M` is cyclic (`p : A → M` surjective), `soc(M) ≠ 0`, and `Ext¹_A(M, M) = 0`,
then `M` is FREE (no `Ext(M, A)` or higher `Ext(M, M)` hypothesis needed!). -/
theorem free_of_cyclic_of_ext_one_self_of_socle {A : Type u} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] (M : ModuleCat.{u} A) (p : A →ₗ[A] M) (hp : Function.Surjective p)
    (hsocM : Nontrivial M → ∃ s : M, s ≠ 0 ∧ ∀ a ∈ maximalIdeal A, a • s = 0)
    (hExt : Subsingleton (Abelian.Ext M M 1)) :
    Module.Free A M := by
  let I : Ideal A := LinearMap.ker p
  by_cases hIbot : I = ⊥
  · have hbij : Function.Bijective p := ⟨LinearMap.ker_eq_bot.mp hIbot, hp⟩
    exact Module.Free.of_equiv (LinearEquiv.ofBijective p hbij)
  · by_cases hItop : I = ⊤
    · have hsub : Subsingleton M := by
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
          right_inv := fun _ => Subsingleton.elim _ _
          map_add' := fun _ _ => (add_zero 0).symm
          map_smul' := fun _ _ => (smul_zero _).symm }
      exact Module.Free.of_equiv e
    · exfalso
      -- M is nontrivial since I ≠ ⊤, so p 1 ≠ 0
      have hM_nt : Nontrivial M := by
        refine ⟨⟨p 1, 0, fun h0 => ?_⟩⟩
        apply hItop
        rw [Ideal.eq_top_iff_one]
        exact LinearMap.mem_ker.mpr h0
      obtain ⟨s, hs_ne, hs_soc⟩ := hsocM hM_nt
      -- By Nakayama on I ≠ ⊥, pick c ∈ I \ (m • I)
      have hI_ne_mI : I ≠ maximalIdeal A • I := by
        intro heq
        have hjac : maximalIdeal A ≤ Ideal.jacobson (⊥ : Ideal A) := by
          rw [IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal A) bot_ne_top]
        have hI_fg : I.FG := IsNoetherian.noetherian I
        have hbot := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal A) I
          hI_fg (by rw [← heq]) hjac
        exact hIbot hbot
      have hc_ex : ∃ c ∈ I, c ∉ maximalIdeal A • I := by
        by_contra h
        push Not at h
        apply hI_ne_mI
        exact le_antisymm h Submodule.smul_le_right
      obtain ⟨c, hcI, hc_not_mI⟩ := hc_ex
      -- Construct nonzero A-linear map f : I → M sending c ↦ s via I / mI → k → M
      let mI : Submodule A I := maximalIdeal A • ⊤
      let Q := I ⧸ mI
      have hQ_tor : Module.IsTorsionBySet A Q (maximalIdeal A) := by
        intro q a
        induction q using Submodule.Quotient.induction_on with
        | H x =>
          change Submodule.Quotient.mk (a.1 • x) = 0
          rw [Submodule.Quotient.mk_eq_zero]
          exact Submodule.smul_mem_smul a.2 Submodule.mem_top
      let : Module (ResidueField A) Q := hQ_tor.module
      have hsmul_mk : ∀ (a : A) (q : Q), (residue A a) • q = a • q := fun _ _ => rfl
      have hc_not_sub : (⟨c, hcI⟩ : I) ∉ mI := by
        intro hmem
        have hmap : ∀ z : I, z ∈ mI → z.1 ∈ maximalIdeal A • I := fun z hz =>
          Submodule.smul_induction_on hz (fun a ha u _ => Submodule.smul_mem_smul ha u.2)
            (fun _ _ hu hv => add_mem hu hv)
        exact hc_not_mI (hmap ⟨c, hcI⟩ hmem)
      have hcQ : (Submodule.Quotient.mk (⟨c, hcI⟩ : I) : Q) ≠ 0 := fun h0 =>
        hc_not_sub ((Submodule.Quotient.mk_eq_zero mI).mp h0)
      let bQ := Module.Free.chooseBasis (ResidueField A) Q
      have hrepr_ne : bQ.repr (Submodule.Quotient.mk (⟨c, hcI⟩ : I) : Q) ≠ 0 := fun h =>
        hcQ (bQ.repr.injective (by simpa using h))
      obtain ⟨i₀, hi₀⟩ : ∃ i, bQ.repr (Submodule.Quotient.mk (⟨c, hcI⟩ : I) : Q) i ≠ 0 := by
        by_contra h
        push Not at h
        exact hrepr_ne (Finsupp.ext h)
      let lk : Q →ₗ[ResidueField A] ResidueField A := bQ.coord i₀
      let l1 : Q →ₗ[ResidueField A] ResidueField A :=
        (lk (Submodule.Quotient.mk (⟨c, hcI⟩ : I)))⁻¹ • lk
      have hl1 : l1 (Submodule.Quotient.mk (⟨c, hcI⟩ : I)) = 1 := inv_mul_cancel₀ hi₀
      let mulS : ResidueField A →ₗ[A] M :=
        (maximalIdeal A).liftQ (LinearMap.toSpanSingleton A M s) (by
          intro a ha
          rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
          exact hs_soc a ha)
      let f : I →ₗ[A] M :=
        { toFun := fun x => mulS (l1 (Submodule.Quotient.mk x))
          map_add' := fun x y => by rw [Submodule.Quotient.mk_add, map_add, map_add]
          map_smul' := fun a x => by
            change mulS (l1 (a • (Submodule.Quotient.mk x : Q))) = a • mulS (l1 (Submodule.Quotient.mk x))
            rw [← hsmul_mk a (Submodule.Quotient.mk x), l1.map_smul]
            exact mulS.map_smul a _ }
      have hfc : f ⟨c, hcI⟩ = s := by
        change mulS (l1 (Submodule.Quotient.mk (⟨c, hcI⟩ : I))) = s
        rw [hl1]
        exact (Submodule.liftQ_apply (maximalIdeal A) (LinearMap.toSpanSingleton A M s) (1 : A)).trans
          (one_smul A s)
      -- By Ext¹(M, M) = 0, f extends to g : A → M.
      -- But I kills M (since M is cyclic with kernel I!), so g(c) = c • g(1) = 0!
      have hSE := shortExact_ker_surj (F := ModuleCat.of A A) p hp
      obtain ⟨g, hg⟩ := ext_one_extend_of_subsingleton M hSE hExt (ModuleCat.ofHom f)
      have hgc : g.hom c = s := by
        have hgx := congrArg (fun h : ModuleCat.of A I ⟶ M => h.hom ⟨c, hcI⟩) hg
        simpa [hfc] using hgx
      -- Show c • y = 0 for every y ∈ M (since y = p a, so c • y = p (c * a) = 0 as c ∈ ker p)
      have hc_kill : ∀ y : M, c • y = 0 := by
        intro y
        obtain ⟨a, rfl⟩ := hp y
        rw [← map_smul, smul_eq_mul]
        exact LinearMap.mem_ker.mp (Ideal.mul_mem_right a I hcI)
      have hgc0 : g.hom c = 0 := by
        calc g.hom c = g.hom (c • (1 : A)) := by rw [smul_eq_mul, mul_one]
          _ = c • g.hom 1 := g.hom.map_smul c 1
          _ = 0 := hc_kill (g.hom 1)
      exact hs_ne (hgc.symm.trans hgc0)

/-- **Corollary I1 (Artinian / 0-dim Gorenstein version)**:
Over ANY Artinian local ring `(A, m, k)`, EVERY cyclic module `M` with `Ext¹_A(M, M) = 0`
is FREE. -/
theorem free_of_cyclic_of_ext_one_self_artinian {A : Type u} [CommRing A] [IsLocalRing A]
    [IsArtinianRing A] (M : ModuleCat.{u} A) (p : A →ₗ[A] M) (hp : Function.Surjective p)
    (hExt : Subsingleton (Abelian.Ext M M 1)) :
    Module.Free A M := by
  have hnil : IsNilpotent (maximalIdeal A) := by
    rw [← IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal A) bot_ne_top]
    exact IsArtinianRing.isNilpotent_jacobson_bot
  obtain ⟨t, ht0⟩ := hnil
  have ht : maximalIdeal A ^ t = ⊥ := by rwa [Ideal.zero_eq_bot] at ht0
  refine free_of_cyclic_of_ext_one_self_of_socle M p hp (fun hnt => ?_) hExt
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

/-- **Theorem I2 (Ideals over ANY Artinian Gorenstein Local Ring)**:
Over ANY Artinian self-injective (0-dimensional Gorenstein) local ring `(A, m, k)`
(characterized by `Ext¹_A(k, A) = 0`), EVERY ideal `I : Ideal A` with `Ext¹_A(I, I) = 0`
is FREE (i.e. `I = ⊥` or `I = ⊤`).
Together with Theorem I1, this shows every nonfree rigid module (`Ext¹(M, M) = 0`) over
a 0-dim Gorenstein local ring must have `μ(M) ≥ 2` AND `dim_k soc(M) ≥ 2`. -/
theorem free_of_ideal_of_ext_one_self_gorenstein {A : Type u} [CommRing A] [IsLocalRing A]
    [IsArtinianRing A]
    (hGor : Subsingleton (Abelian.Ext (ModuleCat.of A (ResidueField A)) (ModuleCat.of A A) 1))
    (I : Ideal A)
    (hExt : Subsingleton (Abelian.Ext (ModuleCat.of A I) (ModuleCat.of A I) 1)) :
    Module.Free A I := by
  -- From 0 → I → A → A/I → 0 with A projective and A self-injective:
  -- Ext¹(A/I, A/I) ≅ Ext²(A/I, I) ≅ Ext¹(I, I) = 0!
  let T := ShortComplex.mk (ModuleCat.ofHom I.subtype) (ModuleCat.ofHom I.mkQ)
    (by ext x; exact (Submodule.Quotient.mk_eq_zero I).mpr x.2)
  have hT : T.ShortExact := shortExact_submodule I
  have hAI_fin : Module.Finite A (A ⧸ I) := Module.Finite.quotient A I
  -- Step 1: Ext²(A/I, I) = 0 from Ext¹(I, I) = 0 and Projective A
  have hExt2 : Subsingleton (Abelian.Ext (ModuleCat.of A (A ⧸ I)) (ModuleCat.of A I) 2) := by
    apply subsingleton_of_forall_eq 0
    intro x
    have hP : Subsingleton (Abelian.Ext (ModuleCat.of A A) (ModuleCat.of A I) 2) :=
      Abelian.Ext.subsingleton_of_projective (ModuleCat.of A A) (ModuleCat.of A I) 1
    obtain ⟨v, rfl⟩ := Abelian.Ext.contravariant_sequence_exact₃ hT (ModuleCat.of A I) x
      (Subsingleton.elim _ _) (add_comm 1 1)
    rw [Subsingleton.elim v 0, Abelian.Ext.comp_zero]
  -- Step 2: Ext¹(A/I, A) = 0 from Gorensteinness (hGor)
  have hExt1A : Subsingleton (Abelian.Ext (ModuleCat.of A (A ⧸ I)) (ModuleCat.of A A) 1) :=
    ext_one_vanishing_of_ext_one_residueField_artinian (ModuleCat.of A A) hGor (ModuleCat.of A (A ⧸ I))
  -- Step 3: Ext¹(A/I, A/I) = 0 from covariant sequence on T (using Ext¹(A/I, A) = 0 and Ext²(A/I, I) = 0)
  have hExt1_AI : Subsingleton (Abelian.Ext (ModuleCat.of A (A ⧸ I)) (ModuleCat.of A (A ⧸ I)) 1) := by
    apply subsingleton_of_forall_eq 0
    intro x
    obtain ⟨v, hv⟩ := Abelian.Ext.covariant_sequence_exact₃ (ModuleCat.of A (A ⧸ I)) hT x
      (add_comm 1 1) (Subsingleton.elim _ _)
    rw [Subsingleton.elim v 0, Abelian.Ext.zero_comp] at hv
    exact hv.symm
  -- Step 4: By Theorem I1, A/I is FREE!
  have hAI_free : Module.Free A (A ⧸ I) :=
    free_of_cyclic_of_ext_one_self_artinian (ModuleCat.of A (A ⧸ I)) I.mkQ
      (Submodule.Quotient.mk_surjective I) hExt1_AI
  -- Step 5: Since A/I is free (hence projective), 0 → I → A → A/I → 0 splits, so I is projective, hence FREE!
  have hExt_split : Subsingleton (Abelian.Ext (ModuleCat.of A (A ⧸ I)) (ModuleCat.of A I) 1) :=
    Abelian.Ext.subsingleton_of_projective (ModuleCat.of A (A ⧸ I)) (ModuleCat.of A I) 0
  obtain ⟨s, hs⟩ := ext_one_extend_of_subsingleton (ModuleCat.of A I) hT hExt_split
    (𝟙 (ModuleCat.of A I))
  have hs_ret : ∀ x : I, s.hom x.1 = x := fun x =>
    congrArg (fun h : ModuleCat.of A I ⟶ ModuleCat.of A I => h.hom x) hs
  have : Module.Projective A I := Module.Projective.of_split I.subtype s.hom (LinearMap.ext hs_ret)
  exact Module.free_of_flat_of_isLocalRing

end TheoremI_TachikawaCyclicAndIdeal

end H1TachikawaCyclicIdeal
