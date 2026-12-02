import Mathlib

open CategoryTheory CategoryTheory.Abelian IsLocalRing

namespace H1FiberProduct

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

theorem subsingleton_ext_of_shortExact_target {R : Type u} [Ring R] (M : ModuleCat.{u} R)
    {T : ShortComplex (ModuleCat.{u} R)} (hT : T.ShortExact) (n : ℕ)
    (h1 : Subsingleton (Abelian.Ext M T.X₁ n)) (h3 : Subsingleton (Abelian.Ext M T.X₃ n)) :
    Subsingleton (Abelian.Ext M T.X₂ n) := by
  apply subsingleton_of_forall_eq 0
  intro x
  obtain ⟨v, hv⟩ := Abelian.Ext.covariant_sequence_exact₂ M hT x (Subsingleton.elim _ _)
  rw [Subsingleton.elim v 0, Abelian.Ext.zero_comp] at hv
  exact hv.symm

theorem subsingleton_ext_fin_free {A : Type u} [CommRing A]
    (M : ModuleCat.{u} A) (n : ℕ)
    (hA : Subsingleton (Abelian.Ext M (ModuleCat.of A A) n)) (r : ℕ) :
    Subsingleton (Abelian.Ext M (ModuleCat.of A (Fin r → A)) n) := by
  induction r with
  | zero =>
    have hzero : Limits.IsZero (ModuleCat.of A (Fin 0 → A)) := by
      rw [Limits.IsZero.iff_id_eq_zero]
      exact ModuleCat.hom_ext (LinearMap.ext fun _ => funext fun i => Fin.elim0 i)
    refine subsingleton_of_forall_eq 0 fun α => ?_
    have h1 : α = α.comp (Abelian.Ext.mk₀ (𝟙 (ModuleCat.of A (Fin 0 → A)))) (add_zero n) :=
      (Abelian.Ext.comp_mk₀_id α).symm
    have hid : 𝟙 (ModuleCat.of A (Fin 0 → A)) = 0 := hzero.eq_of_src _ _
    rw [h1, hid, Abelian.Ext.mk₀_zero, Abelian.Ext.comp_zero]
  | succ r ihr =>
    let i1 : A →ₗ[A] (Fin (r + 1) → A) :=
      { toFun := fun c j => if j = 0 then c else 0
        map_add' := fun c₁ c₂ => by ext j; dsimp; split_ifs <;> simp
        map_smul' := fun a c => by ext j; dsimp; split_ifs <;> simp }
    let p2 : (Fin (r + 1) → A) →ₗ[A] (Fin r → A) :=
      { toFun := fun f j => f j.succ
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hSE : (ShortComplex.mk (ModuleCat.ofHom i1) (ModuleCat.ofHom p2) (by
        ext j; simp [i1, p2]; rfl)).ShortExact :=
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
    exact subsingleton_ext_of_shortExact_target M hSE n hA ihr

/-- Minimal free cover of any finitely generated module over a commutative local ring. -/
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
      map_smul' := fun a v => by
        simp [Finset.smul_sum, mul_smul] }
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
    -- Apply Nakayama to the quotient M ⧸ LinearMap.range p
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

/-- Unified socle lifting for a single coordinate vector `c = b • e_j ∈ ker w \ m(ker w)`. -/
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

section FiberProductARC

/-- Core contradiction: if `I ⊔ J = m`, `I ⊓ J = ⊥`, `I * J = ⊥`, `J ≠ ⊥`,
`soc(A) ∩ I ≠ 0`, and `X` is a nonzero finite module killed by `J` with `Ext¹_A(X, A) = 0`,
then we derive `False`. -/
theorem false_of_annihilated_factor_ext_one {A : Type u} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] {I J : Ideal A}
    (hsup : I ⊔ J = maximalIdeal A) (hinf : I ⊓ J = ⊥) (hmul : I * J = ⊥)
    (hJ : J ≠ ⊥)
    (hsocI : ∃ s ∈ I, s ≠ 0 ∧ ∀ a ∈ maximalIdeal A, a * s = 0)
    (X : ModuleCat.{u} A) [Module.Finite A X]
    (hX_ne : Nontrivial X)
    (hJ_kill : ∀ b ∈ J, ∀ x : X, b • x = 0)
    (hExt : Subsingleton (Abelian.Ext X (ModuleCat.of A A) 1)) : False := by
  obtain ⟨t, w, hw_surj, hw_min⟩ := exists_minimal_free_cover (A := A) X
  have ht : 0 < t := by
    by_contra ht0
    have htz : t = 0 := by omega
    subst htz
    obtain ⟨x, y, hxy⟩ := hX_ne.exists_pair_ne
    obtain ⟨u, rfl⟩ := hw_surj x
    obtain ⟨v, rfl⟩ := hw_surj y
    exact hxy (congrArg w (funext fun i => Fin.elim0 i))
  -- By Nakayama on J ≠ ⊥, there exists b ∈ J \ (m • J)
  have hJ_ne_mJ : J ≠ maximalIdeal A • J := by
    intro heq
    have hjac : maximalIdeal A ≤ Ideal.jacobson (⊥ : Ideal A) := by
      rw [IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal A) bot_ne_top]
    have hJ_fg : J.FG := IsNoetherian.noetherian J
    have hbot := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal A) J
      hJ_fg (by rw [← heq]) hjac
    exact hJ hbot
  have hb_ex : ∃ b ∈ J, b ∉ maximalIdeal A • J := by
    by_contra h
    push Not at h
    apply hJ_ne_mJ
    apply le_antisymm h
    exact Submodule.smul_le_right
  obtain ⟨b, hbJ, hb_not_mJ⟩ := hb_ex
  let j0 : Fin t := ⟨0, ht⟩
  have hb_ker : Pi.single j0 b ∈ LinearMap.ker w := by
    rw [LinearMap.mem_ker]
    have h1 : Pi.single j0 b = b • Pi.single j0 (1 : A) := by ext i; simp [Pi.single_apply]
    rw [h1, map_smul]
    exact hJ_kill b hbJ _
  -- Show c = Pi.single j0 b ∉ m • ⊤ inside ker w
  have hb_not_rad : (⟨Pi.single j0 b, hb_ker⟩ : LinearMap.ker w) ∉
      (maximalIdeal A • (⊤ : Submodule A (LinearMap.ker w))) := by
    intro hmem
    -- Push into G = (Fin t → A): c.1 ∈ m • ker w ≤ m² • ⊤
    have hc_mW : Pi.single j0 b ∈ maximalIdeal A • LinearMap.ker w := by
      have hmap : ∀ z : LinearMap.ker w,
          z ∈ (maximalIdeal A • (⊤ : Submodule A (LinearMap.ker w))) →
          z.1 ∈ maximalIdeal A • LinearMap.ker w := by
        intro z hz
        refine Submodule.smul_induction_on hz (fun r hr u _ => Submodule.smul_mem_smul hr u.2)
          (fun u v hu hv => add_mem hu hv)
      exact hmap _ hmem
    have hc_m2 : Pi.single j0 b ∈ maximalIdeal A ^ 2 • (⊤ : Submodule A (Fin t → A)) := by
      have hle : maximalIdeal A • LinearMap.ker w ≤ maximalIdeal A ^ 2 • (⊤ : Submodule A (Fin t → A)) := by
        calc maximalIdeal A • LinearMap.ker w
            ≤ maximalIdeal A • (maximalIdeal A • (⊤ : Submodule A (Fin t → A))) :=
              Submodule.smul_mono le_rfl hw_min
          _ = (maximalIdeal A * maximalIdeal A) • (⊤ : Submodule A (Fin t → A)) := (mul_smul _ _ _).symm
          _ = maximalIdeal A ^ 2 • (⊤ : Submodule A (Fin t → A)) := by rw [pow_two]
      exact hle hc_mW
    -- Extract coordinate j0: b ∈ m²
    have hb_m2 : b ∈ maximalIdeal A ^ 2 := by
      have hcoord : ∀ v : Fin t → A, v ∈ maximalIdeal A ^ 2 • (⊤ : Submodule A (Fin t → A)) →
          v j0 ∈ maximalIdeal A ^ 2 := by
        intro v hv
        refine Submodule.smul_induction_on hv (fun r hr u _ => ?_)
          (fun u v hu hv => add_mem hu hv)
        exact Ideal.mul_mem_right (u j0) _ hr
      simpa [Pi.single_apply] using hcoord (Pi.single j0 b) hc_m2
    -- Since m = I ⊔ J and I * J = ⊥, m² ≤ I ⊔ (m • J)
    have hm2_eq : maximalIdeal A ^ 2 ≤ I ⊔ (maximalIdeal A • J) := by
      rw [pow_two, Ideal.mul_le]
      intro x hx y hy
      rw [← hsup, Submodule.mem_sup] at hx hy
      obtain ⟨x1, hx1, x2, hx2, rfl⟩ := hx
      obtain ⟨y1, hy1, y2, hy2, rfl⟩ := hy
      have hx1y2 : x1 * y2 = 0 := by
        have hm : x1 * y2 ∈ I * J := Ideal.mul_mem_mul hx1 hy2
        rw [hmul] at hm
        exact Ideal.mem_bot.mp hm
      have hx2y1 : x2 * y1 = 0 := by
        have hm : y1 * x2 ∈ I * J := Ideal.mul_mem_mul hy1 hx2
        rw [hmul] at hm
        rw [mul_comm]
        exact Ideal.mem_bot.mp hm
      have hring : (x1 + x2) * (y1 + y2) = x1 * y1 + x2 * y2 := by
        calc (x1 + x2) * (y1 + y2) = x1 * y1 + x1 * y2 + x2 * y1 + x2 * y2 := by ring
          _ = x1 * y1 + 0 + 0 + x2 * y2 := by rw [hx1y2, hx2y1]
          _ = x1 * y1 + x2 * y2 := by ring
      rw [hring]
      have hx2m : x2 ∈ maximalIdeal A := by rw [← hsup]; exact Submodule.mem_sup_right hx2
      exact Submodule.add_mem_sup (Ideal.mul_mem_right y1 I hx1) (Submodule.smul_mem_smul hx2m hy2)
    have hb_sup := hm2_eq hb_m2
    rw [Submodule.mem_sup] at hb_sup
    obtain ⟨u, huI, v, hv_mJ, huv⟩ := hb_sup
    have hvJ : v ∈ J := Submodule.smul_le_right hv_mJ
    have huJ : u ∈ J := by
      have : u = b - v := by rw [← huv]; ring
      rw [this]
      exact sub_mem hbJ hvJ
    have hu0 : u = 0 := by
      have hmem : u ∈ I ⊓ J := ⟨huI, huJ⟩
      rw [hinf] at hmem
      exact Ideal.mem_bot.mp hmem
    rw [hu0, zero_add] at huv
    exact hb_not_mJ (huv ▸ hv_mJ)
  obtain ⟨s₁, hs₁I, hs₁_ne, hs₁_soc⟩ := hsocI
  have hs₁_span : s₁ ∈ Ideal.span {b} :=
    socle_le_principal_of_ext_one_ring w hw_surj hExt j0 b hb_ker hb_not_rad s₁ hs₁_soc
  have hs₁J : s₁ ∈ J := (Ideal.span_singleton_le_iff_mem J).mpr hbJ hs₁_span
  have hs₁0 : s₁ = 0 := by
    have hmem : s₁ ∈ I ⊓ J := ⟨hs₁I, hs₁J⟩
    rw [hinf] at hmem
    exact Ideal.mem_bot.mp hmem
  exact hs₁_ne hs₁0

/-- **Theorem E (Full Auslander–Reiten Conjecture for Nontrivial Fiber Products — Noetherian version)**.
Let `(A, m, k)` be a commutative Noetherian local ring whose maximal ideal decomposes as
`m = I ⊕ J` with `I ≠ 0`, `J ≠ 0`, `I * J = 0`, and `soc(A) ∩ I ≠ 0`, `soc(A) ∩ J ≠ 0`.
Then EVERY finitely generated `A`-module `M` with `Ext¹_A(M, A) = 0` and `Ext³_A(M, A) = 0`
(no `Ext²(M, A)` or `Ext^i(M, M)` hypothesis needed!) is FREE. -/
theorem free_of_fiber_product_noetherian {A : Type u} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] {I J : Ideal A}
    (hsup : I ⊔ J = maximalIdeal A) (hinf : I ⊓ J = ⊥) (hmul : I * J = ⊥)
    (hI : I ≠ ⊥) (hJ : J ≠ ⊥)
    (hsocI : ∃ s ∈ I, s ≠ 0 ∧ ∀ a ∈ maximalIdeal A, a * s = 0)
    (hsocJ : ∃ s ∈ J, s ≠ 0 ∧ ∀ a ∈ maximalIdeal A, a * s = 0)
    (M : ModuleCat.{u} A) [Module.Finite A M]
    (h1 : Subsingleton (Abelian.Ext M (ModuleCat.of A A) 1))
    (h3 : Subsingleton (Abelian.Ext M (ModuleCat.of A A) 3)) :
    Module.Free A M := by
  obtain ⟨r₀, p, hp_surj, hp_min⟩ := exists_minimal_free_cover (A := A) M
  let K := LinearMap.ker p
  have hK_fin : Module.Finite A K := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian K)
  obtain ⟨r₁, q, hq_surj, hq_min⟩ := exists_minimal_free_cover (A := A) K
  let L := LinearMap.ker q
  by_cases hLbot : L = ⊥
  · -- K ≅ Fin r₁ → A is finite free, so Ext¹(M, K) = 0 and 0 → K → F → M → 0 splits
    have hq_bij : Function.Bijective q := ⟨LinearMap.ker_eq_bot.mp hLbot, hq_surj⟩
    let eK : (Fin r₁ → A) ≃ₗ[A] K := LinearEquiv.ofBijective q hq_bij
    have hExtF : Subsingleton (Abelian.Ext M (ModuleCat.of A (Fin r₁ → A)) 1) :=
      subsingleton_ext_fin_free M 1 h1 r₁
    have hExtK : Subsingleton (Abelian.Ext M (ModuleCat.of A K) 1) := by
      refine subsingleton_of_forall_eq 0 fun α => ?_
      let iso : ModuleCat.of A (Fin r₁ → A) ≅ ModuleCat.of A K := eK.toModuleIso
      let β := α.comp (Abelian.Ext.mk₀ iso.inv) (add_zero 1)
      have hβ : β = 0 := Subsingleton.elim β 0
      have h1' : β.comp (Abelian.Ext.mk₀ iso.hom) (add_zero 1) = 0 := by
        rw [hβ, Abelian.Ext.zero_comp]
      have h2' : β.comp (Abelian.Ext.mk₀ iso.hom) (add_zero 1) = α := by
        dsimp only [β]
        rw [Abelian.Ext.comp_assoc α (Abelian.Ext.mk₀ iso.inv) (Abelian.Ext.mk₀ iso.hom)
              (add_zero 1) (zero_add 0) (by omega),
            Abelian.Ext.mk₀_comp_mk₀, iso.inv_hom_id, Abelian.Ext.comp_mk₀_id]
      rw [← h2', h1']
    have hSEp := shortExact_ker_surj (F := ModuleCat.of A (Fin r₀ → A)) p hp_surj
    obtain ⟨s, hs⟩ := ext_one_extend_of_subsingleton (ModuleCat.of A K) hSEp hExtK
      (𝟙 (ModuleCat.of A K))
    -- Construct a right-inverse to p from the splitting s : F → K of K.subtype
    have hs_ret : ∀ k : K, s.hom k.1 = k := fun k =>
      congrArg (fun h : ModuleCat.of A K ⟶ ModuleCat.of A K => h.hom k) hs
    have hsplit_p : ∃ σ : M →ₗ[A] (Fin r₀ → A), p.comp σ = LinearMap.id := by
      let πF : (Fin r₀ → A) →ₗ[A] (Fin r₀ → A) := LinearMap.id - K.subtype.comp s.hom
      have hker_le : LinearMap.ker p ≤ LinearMap.ker πF := by
        intro x hx
        rw [LinearMap.mem_ker]
        change x - (s.hom x).1 = 0
        have := hs_ret ⟨x, hx⟩
        rw [this]
        exact sub_self x
      let eQ : ((Fin r₀ → A) ⧸ K) ≃ₗ[A] M := LinearMap.quotKerEquivOfSurjective p hp_surj
      let σ : M →ₗ[A] (Fin r₀ → A) := (K.liftQ πF hker_le).comp eQ.symm.toLinearMap
      refine ⟨σ, LinearMap.ext fun y => ?_⟩
      obtain ⟨x, rfl⟩ := hp_surj y
      have heQ : eQ.symm (p x) = Submodule.Quotient.mk x := by
        apply eQ.injective
        rw [eQ.apply_symm_apply]
        rfl
      change p ((K.liftQ πF hker_le) (eQ.symm (p x))) = p x
      rw [heQ, Submodule.liftQ_apply]
      change p (x - (s.hom x).1) = p x
      rw [map_sub, (s.hom x).2, sub_zero]
    obtain ⟨σ, hσ⟩ := hsplit_p
    have : Module.Projective A M := Module.Projective.of_split σ p hσ
    exact Module.free_of_flat_of_isLocalRing
  · -- L = ker q ≠ ⊥; split L = L₁ ⊕ L₂ where L₁ ≤ I G, L₂ ≤ J G
    exfalso
    have hSEp := shortExact_ker_surj (F := ModuleCat.of A (Fin r₀ → A)) p hp_surj
    have hSEq := shortExact_ker_surj (F := ModuleCat.of A (Fin r₁ → A)) (N := ModuleCat.of A K) q hq_surj
    have hExtK2 : Subsingleton (Abelian.Ext (ModuleCat.of A K) (ModuleCat.of A A) 2) :=
      ext_succ_kernel_of_subsingleton (ModuleCat.of A A) hSEp 1 h3
    have hExtL1 : Subsingleton (Abelian.Ext (ModuleCat.of A L) (ModuleCat.of A A) 1) :=
      ext_succ_kernel_of_subsingleton (ModuleCat.of A A) hSEq 0 hExtK2
    -- Helper: every coordinate of any element of m • (⊤ : Submodule A (Fin n → A)) lies in m
    have hcoord_m : ∀ {n : ℕ} (v : Fin n → A),
        v ∈ maximalIdeal A • (⊤ : Submodule A (Fin n → A)) → ∀ i : Fin n, v i ∈ maximalIdeal A := by
      intro n v hv i
      refine Submodule.smul_induction_on hv (fun a ha u _ => Ideal.mul_mem_right (u i) _ ha)
        (fun u v hu hv => add_mem hu hv)
    -- Define L₁ and L₂ as submodules of L
    let L₁ : Submodule A L :=
      { carrier := { g : L | ∀ j : Fin r₁, g.1 j ∈ I }
        add_mem' := fun hx hy j => add_mem (hx j) (hy j)
        zero_mem' := fun _ => zero_mem I
        smul_mem' := fun a _ hx j => Ideal.mul_mem_left I a (hx j) }
    let L₂ : Submodule A L :=
      { carrier := { g : L | ∀ j : Fin r₁, g.1 j ∈ J }
        add_mem' := fun hx hy j => add_mem (hx j) (hy j)
        zero_mem' := fun _ => zero_mem J
        smul_mem' := fun a _ hx j => Ideal.mul_mem_left J a (hx j) }
    -- Every g ∈ L splits uniquely as g = g₁ + g₂ with g₁ ∈ L₁, g₂ ∈ L₂
    have hsplit_L : ∀ g : L, ∃ (g₁ : L₁) (g₂ : L₂), g = g₁.1 + g₂.1 := by
      intro g
      have hg_m : ∀ j : Fin r₁, g.1 j ∈ I ⊔ J := by
        intro j
        rw [hsup]
        exact hcoord_m g.1 (hq_min g.2) j
      have hdecomp_j : ∀ j : Fin r₁, ∃ u v : A, u ∈ I ∧ v ∈ J ∧ u + v = g.1 j := by
        intro j
        obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp (hg_m j)
        exact ⟨u, v, hu, hv, huv⟩
      choose u v hu hv huv using hdecomp_j
      -- Show q u has all coordinates in I, and q v has all coordinates in J
      have hqu_I : ∀ i : Fin r₀, (q u).1 i ∈ I := by
        have hu_eq : u = ∑ j : Fin r₁, u j • Pi.single j (1 : A) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        have hqu_sum : (q u).1 = ∑ j : Fin r₁, u j • (q (Pi.single j (1 : A))).1 := by
          conv_lhs => rw [hu_eq]
          rw [map_sum]
          simp only [Submodule.coe_sum, map_smul, SetLike.val_smul]
        intro i
        rw [hqu_sum, Finset.sum_apply]
        refine Ideal.sum_mem I fun j _ => ?_
        change u j * (q (Pi.single j (1 : A))).1 i ∈ I
        exact Ideal.mul_mem_right _ I (hu j)
      have hqv_J : ∀ i : Fin r₀, (q v).1 i ∈ J := by
        have hv_eq : v = ∑ j : Fin r₁, v j • Pi.single j (1 : A) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        have hqv_sum : (q v).1 = ∑ j : Fin r₁, v j • (q (Pi.single j (1 : A))).1 := by
          conv_lhs => rw [hv_eq]
          rw [map_sum]
          simp only [Submodule.coe_sum, map_smul, SetLike.val_smul]
        intro i
        rw [hqv_sum, Finset.sum_apply]
        refine Ideal.sum_mem J fun j _ => ?_
        change v j * (q (Pi.single j (1 : A))).1 i ∈ J
        exact Ideal.mul_mem_right _ J (hv j)
      have hqu_add_qv : q u + q v = 0 := by
        have hadd : u + v = g.1 := funext huv
        rw [← map_add, hadd]
        exact g.2
      have hqu0 : q u = 0 := by
        apply Subtype.ext
        funext i
        have hneg : (q u).1 i = -((q v).1 i) := by
          have := congrArg (fun x : K => x.1 i) hqu_add_qv
          change (q u).1 i + (q v).1 i = 0 at this
          exact eq_neg_of_add_eq_zero_left this
        have hmemJ : (q u).1 i ∈ J := by rw [hneg]; exact neg_mem (hqv_J i)
        exact Ideal.mem_bot.mp (hinf ▸ (⟨hqu_I i, hmemJ⟩ : (q u).1 i ∈ I ⊓ J))
      have hqv0 : q v = 0 := by
        rw [hqu0, zero_add] at hqu_add_qv
        exact hqu_add_qv
      refine ⟨⟨⟨u, hqu0⟩, hu⟩, ⟨⟨v, hqv0⟩, hv⟩, ?_⟩
      apply Subtype.ext
      exact (funext huv).symm
    have hdisj : L₁ ⊓ L₂ = ⊥ := by
      rw [eq_bot_iff]
      intro g ⟨hg₁, hg₂⟩
      rw [Submodule.mem_bot]
      apply Subtype.ext
      funext j
      exact Ideal.mem_bot.mp (hinf ▸ (⟨hg₁ j, hg₂ j⟩ : g.1 j ∈ I ⊓ J))
    -- Construct projections π₁ : L → L₁ and π₂ : L → L₂
    have huniq : ∀ (g : L) (a₁ b₁ : L₁) (a₂ b₂ : L₂),
        g = a₁.1 + a₂.1 → g = b₁.1 + b₂.1 → a₁ = b₁ ∧ a₂ = b₂ := by
      intro g a₁ b₁ a₂ b₂ ha hb
      have hdiff : a₁.1 - b₁.1 = b₂.1 - a₂.1 := by
        rw [sub_eq_sub_iff_add_eq_add, ← ha, add_comm b₂.1, ← hb]
      have hmem1 : a₁.1 - b₁.1 ∈ L₁ := sub_mem a₁.2 b₁.2
      have hmem2 : a₁.1 - b₁.1 ∈ L₂ := by rw [hdiff]; exact sub_mem b₂.2 a₂.2
      have h0 : a₁.1 - b₁.1 = 0 := by
        have hmem : a₁.1 - b₁.1 ∈ L₁ ⊓ L₂ := ⟨hmem1, hmem2⟩
        rw [hdisj] at hmem
        exact (Submodule.mem_bot A).mp hmem
      have h1eq : a₁ = b₁ := Subtype.ext (sub_eq_zero.mp h0)
      have h2eq : a₂ = b₂ := Subtype.ext (sub_eq_zero.mp (by rw [← hdiff, h0])).symm
      exact ⟨h1eq, h2eq⟩
    choose proj1 proj2 hproj using hsplit_L
    let π₁ : L →ₗ[A] L₁ :=
      { toFun := proj1
        map_add' := fun x y =>
          (huniq (x + y) (proj1 (x + y)) (proj1 x + proj1 y) (proj2 (x + y)) (proj2 x + proj2 y)
            (hproj (x + y)) (by
              conv_lhs => rw [hproj x, hproj y]
              simp only [Submodule.coe_add]
              abel)).1
        map_smul' := fun a x =>
          (huniq (a • x) (proj1 (a • x)) (a • proj1 x) (proj2 (a • x)) (a • proj2 x)
            (hproj (a • x)) (by
              conv_lhs => rw [hproj x]
              simp only [smul_add, SetLike.val_smul])).1 }
    let π₂ : L →ₗ[A] L₂ :=
      { toFun := proj2
        map_add' := fun x y =>
          (huniq (x + y) (proj1 (x + y)) (proj1 x + proj1 y) (proj2 (x + y)) (proj2 x + proj2 y)
            (hproj (x + y)) (by
              conv_lhs => rw [hproj x, hproj y]
              simp only [Submodule.coe_add]
              abel)).2
        map_smul' := fun a x =>
          (huniq (a • x) (proj1 (a • x)) (a • proj1 x) (proj2 (a • x)) (a • proj2 x)
            (hproj (a • x)) (by
              conv_lhs => rw [hproj x]
              simp only [smul_add, SetLike.val_smul])).2 }
    have hret1 : ModuleCat.ofHom L₁.subtype ≫ ModuleCat.ofHom π₁ = 𝟙 (ModuleCat.of A L₁) := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact (huniq x.1 (proj1 x.1) x (proj2 x.1) 0 (hproj x.1) (by simp)).1
    have hret2 : ModuleCat.ofHom L₂.subtype ≫ ModuleCat.ofHom π₂ = 𝟙 (ModuleCat.of A L₂) := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact (huniq x.1 (proj1 x.1) 0 (proj2 x.1) x (hproj x.1) (by simp)).2
    have hExtL₁ : Subsingleton (Abelian.Ext (ModuleCat.of A L₁) (ModuleCat.of A A) 1) :=
      subsingleton_ext_of_retract (ModuleCat.ofHom L₁.subtype) (ModuleCat.ofHom π₁) hret1 1 hExtL1
    have hExtL₂ : Subsingleton (Abelian.Ext (ModuleCat.of A L₂) (ModuleCat.of A A) 1) :=
      subsingleton_ext_of_retract (ModuleCat.ofHom L₂.subtype) (ModuleCat.ofHom π₂) hret2 1 hExtL1
    have hL_fin : Module.Finite A L := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian L)
    have hL₁_fin : Module.Finite A L₁ := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian L₁)
    have hL₂_fin : Module.Finite A L₂ := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian L₂)
    -- Since L ≠ ⊥, either L₁ or L₂ is nontrivial
    have hne : ∃ g : L, g ≠ 0 := by
      by_contra h
      push Not at h
      apply hLbot
      rw [eq_bot_iff]
      intro x hx
      exact (Submodule.mem_bot A).mpr (congrArg Subtype.val (h ⟨x, hx⟩))
    obtain ⟨g₀, hg₀⟩ := hne
    by_cases h1ne : proj1 g₀ ≠ 0
    · have hnt : Nontrivial L₁ := ⟨⟨proj1 g₀, 0, h1ne⟩⟩
      have hJ_kill : ∀ b ∈ J, ∀ x : L₁, b • x = 0 := by
        intro b hb x
        apply Subtype.ext; apply Subtype.ext; funext j
        have hmem : x.1.1 j * b ∈ I * J := Ideal.mul_mem_mul (x.2 j) hb
        rw [hmul] at hmem
        change b * x.1.1 j = 0
        rw [mul_comm]
        exact Ideal.mem_bot.mp hmem
      exact false_of_annihilated_factor_ext_one hsup hinf hmul hJ hsocI
        (ModuleCat.of A L₁) hnt hJ_kill hExtL₁
    · push Not at h1ne
      have h2ne : proj2 g₀ ≠ 0 := by
        intro h2z
        apply hg₀
        rw [hproj g₀, h1ne, h2z]
        simp
      have hnt : Nontrivial L₂ := ⟨⟨proj2 g₀, 0, h2ne⟩⟩
      have hI_kill : ∀ a ∈ I, ∀ x : L₂, a • x = 0 := by
        intro a ha x
        apply Subtype.ext; apply Subtype.ext; funext j
        have hmem : a * x.1.1 j ∈ I * J := Ideal.mul_mem_mul ha (x.2 j)
        rw [hmul] at hmem
        exact Ideal.mem_bot.mp hmem
      exact false_of_annihilated_factor_ext_one ((sup_comm (a := J) (b := I)).trans hsup)
        ((inf_comm (a := J) (b := I)).trans hinf)
        (mul_comm J I ▸ hmul) hI hsocJ (ModuleCat.of A L₂) hnt hI_kill hExtL₂

/-- **Theorem E (Artinian Corollary)**:
Over ANY Artinian local ring `(A, m, k)` whose maximal ideal is a nontrivial fiber-product
direct sum `m = I ⊕ J` (`I ≠ 0`, `J ≠ 0`, `I * J = 0`), e.g. `T₂ = k[x,y]/(xy, x⁴, y⁴)` or any
`k[x,y]/(xy, x^a, y^b)`, EVERY finitely generated module `M` with `Ext¹_A(M, A) = 0` and
`Ext³_A(M, A) = 0` is FREE. -/
theorem free_of_fiber_product_artinian {A : Type u} [CommRing A] [IsLocalRing A]
    [IsArtinianRing A] {I J : Ideal A}
    (hsup : I ⊔ J = maximalIdeal A) (hinf : I ⊓ J = ⊥) (hmul : I * J = ⊥)
    (hI : I ≠ ⊥) (hJ : J ≠ ⊥)
    (M : ModuleCat.{u} A) [Module.Finite A M]
    (h1 : Subsingleton (Abelian.Ext M (ModuleCat.of A A) 1))
    (h3 : Subsingleton (Abelian.Ext M (ModuleCat.of A A) 3)) :
    Module.Free A M := by
  have hnil : IsNilpotent (maximalIdeal A) := by
    rw [← IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal A) bot_ne_top]
    exact IsArtinianRing.isNilpotent_jacobson_bot
  obtain ⟨t, ht0⟩ := hnil
  have ht : maximalIdeal A ^ t = ⊥ := by rwa [Ideal.zero_eq_bot] at ht0
  have hex_soc : ∀ (K : Ideal A), K ≠ ⊥ → ∃ s ∈ K, s ≠ 0 ∧ ∀ a ∈ maximalIdeal A, a * s = 0 := by
    intro K hK
    have hstep : ∀ k : ℕ, maximalIdeal A ^ k * K = ⊥ →
        ∃ n : ℕ, maximalIdeal A ^ n * K ≠ ⊥ ∧ maximalIdeal A ^ (n + 1) * K = ⊥ := by
      intro k
      induction k with
      | zero =>
        intro hk0
        exfalso
        rw [pow_zero, one_mul] at hk0
        exact hK hk0
      | succ k ih =>
        intro hk1
        by_cases h0 : maximalIdeal A ^ k * K = ⊥
        · exact ih h0
        · exact ⟨k, h0, hk1⟩
    obtain ⟨n, hn_ne, hn_succ⟩ := hstep t (by rw [ht, ← Ideal.zero_eq_bot, zero_mul])
    have hmem : ∃ s : A, s ∈ maximalIdeal A ^ n * K ∧ s ≠ 0 := by
      by_contra h
      push Not at h
      apply hn_ne
      rw [eq_bot_iff]
      intro x hx
      exact Ideal.mem_bot.mpr (h x hx)
    obtain ⟨s, hs_mem, hs_ne⟩ := hmem
    have hsK : s ∈ K :=
      Submodule.mul_induction_on hs_mem (fun a _ b hb => Ideal.mul_mem_left K a hb)
        (fun _ _ hu hv => add_mem hu hv)
    refine ⟨s, hsK, hs_ne, fun a ha => ?_⟩
    have hprod1 : a * s ∈ maximalIdeal A * (maximalIdeal A ^ n * K) :=
      Ideal.mul_mem_mul ha hs_mem
    have hprod_eq : maximalIdeal A * (maximalIdeal A ^ n * K) = maximalIdeal A ^ (n + 1) * K := by
      rw [← mul_assoc, ← pow_succ']
    rw [hprod_eq, hn_succ] at hprod1
    exact Ideal.mem_bot.mp hprod1
  exact free_of_fiber_product_noetherian hsup hinf hmul hI hJ (hex_soc I hI) (hex_soc J hJ) M h1 h3

end FiberProductARC

end H1FiberProduct
