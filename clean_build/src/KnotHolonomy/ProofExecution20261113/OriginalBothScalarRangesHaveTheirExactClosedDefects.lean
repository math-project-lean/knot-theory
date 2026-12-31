import KnotHolonomy.ProofExecution20261113.OriginalExtendedScalarKernelIsItsActualSingleAxis
import KnotHolonomy.ProofExecution20261113.OriginalActualReferenceHasItsSameGlobalZeroSlotControl
import KnotHolonomy.ProofExecution20261113.OriginalReferenceScalarHasBothCompleteNativeTails
import KnotHolonomy.ProofExecution20261113.OriginalTrueEndsScalarBodyHasItsActualCompactError
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientCoverGeometry
import KnotHolonomy.ProofExecution20261113.OriginalScalarASDHodgeCoercivityFromItsActualCompactRestriction
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientFoundation

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open ASDSectors KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open CovariantSobolev
open KnotHolonomy.Dots.Development.GaugeGeometry
open PhysicalTangentMetric PhysicalTangentMetric.PhysicalTangent
open KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 26000000
set_option synthInstance.maxHeartbeats 560000

local instance (priority := high) actualScalarClosureBorel127
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    MeasurableSpace ↥G.complementOpen := borel (ASDGeometry.Complement G)

namespace KnotHolonomy.ProofExecution20261113.OriginalBothScalarRangesHaveTheirExactClosedDefects
universe u

/-- At a fixed centre the two transition reads are inverse units on its base,
and both are zero outside. Neither the chosen bundle nor its atlas is changed. -/
private theorem bothDirectionsOfTheSameFrame
    {P : Type*} [TopologicalSpace P] (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (V : P → Type*)
    [∀ p, AddCommMonoid (V p)] [∀ p, Module ℝ (V p)] [∀ p, TopologicalSpace (V p)]
    [TopologicalSpace (Bundle.TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V] (a : P) :
    let M := F →L[ℝ] F
    @Measurable P M (borel P) (borel M)
      (fun q => ((trivializationAt F V q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt F V a).symmL ℝ q)) ↔
    @Measurable P M (borel P) (borel M)
      (fun q => ((trivializationAt F V a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt F V q).symmL ℝ q)) := by
  classical
  intro M
  letI : MeasurableSpace P := borel P
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  let U := {b : M | IsUnit b}
  have hInv : Measurable (Ring.inverse : M → M) := by
    have hU : IsOpen U := Units.isOpen
    have hu : ContinuousOn (Ring.inverse : M → M) U := by
      rintro b ⟨u,rfl⟩
      exact (NormedRing.inverse_continuousAt u).continuousWithinAt
    have he : (Ring.inverse : M → M) =
        U.piecewise Ring.inverse (fun _ => (0 : M)) := by
      funext b
      by_cases hb : b ∈ U
      · rw [Set.piecewise_eq_of_mem _ _ _ hb]
      · rw [Set.piecewise_eq_of_notMem _ _ _ hb]
        exact Ring.inverse_non_unit b hb
    rw [he]
    exact hu.measurable_piecewise continuousOn_const hU.measurableSet
  let T := fun q : P => trivializationAt F V q
  let f : P → M := fun q => ((T q).continuousLinearMapAt ℝ q).comp ((T a).symmL ℝ q)
  let g : P → M := fun q => ((T a).continuousLinearMapAt ℝ q).comp ((T q).symmL ℝ q)
  have hfg (q : P) : Ring.inverse (f q) = g q ∧ Ring.inverse (g q) = f q := by
    have hq : q ∈ (T q).baseSet := FiberBundle.mem_baseSet_trivializationAt F V q
    by_cases ha : q ∈ (T a).baseSet
    · have h₁ : f q * g q = (1 : M) := by
        apply ContinuousLinearMap.ext
        intro x
        change (T q).continuousLinearMapAt ℝ q ((T a).symmL ℝ q
          ((T a).continuousLinearMapAt ℝ q ((T q).symmL ℝ q x))) = x
        rw [(T a).symmL_continuousLinearMapAt ha,(T q).continuousLinearMapAt_symmL hq]
      have h₂ : g q * f q = (1 : M) := by
        apply ContinuousLinearMap.ext
        intro x
        change (T a).continuousLinearMapAt ℝ q ((T q).symmL ℝ q
          ((T q).continuousLinearMapAt ℝ q ((T a).symmL ℝ q x))) = x
        rw [(T q).symmL_continuousLinearMapAt hq,(T a).continuousLinearMapAt_symmL ha]
      let u : Mˣ := ⟨f q,g q,h₁,h₂⟩
      exact ⟨Ring.inverse_unit u,Ring.inverse_unit u⁻¹⟩
    · have hf : f q = 0 := by
        apply ContinuousLinearMap.ext
        intro x
        change (T q).continuousLinearMapAt ℝ q ((T a).symmL ℝ q x) = 0
        rw [(T a).symmL_apply_of_notMem ha,map_zero]
      have hg : g q = 0 := by
        apply ContinuousLinearMap.ext
        intro x
        change (T a).linearMapAt ℝ q ((T q).symmL ℝ q x) = 0
        rw [(T a).linearMapAt_def_of_notMem ha] <;> rfl
      rw [hf,hg,Ring.inverse_zero]
      exact ⟨rfl,rfl⟩
  change Measurable f ↔ Measurable g
  constructor
  · intro hf
    rw [show g = Ring.inverse ∘ f from funext fun q => (hfg q).1.symm]
    exact hInv.comp hf
  · intro hg
    rw [show f = Ring.inverse ∘ g from funext fun q => (hfg q).2.symm]
    exact hInv.comp hg

private theorem solveOnAnchoredSlice
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (L : X →L[ℝ] Y) (col : Bool → ℝ →L[ℝ] Y) (yJ : Y) (x₀ : X)
    (hne : yJ ≠ 0)
    (hline : L.rangeᗮ ⊓ (ℝ ∙ col false 1)ᗮ ⊓ (ℝ ∙ col true 1)ᗮ = ℝ ∙ yJ)
    (hiff : ∀ (x : X) (s t : ℝ), L x + col false s + col true t = 0 ↔ s = t ∧ x = s • x₀)
    (cL : ℝ) (hcL : 0 < cL) (hCoercive : ∀ x : X, cL * ‖x‖^2 ≤ ‖L x‖^2) :
    L.ker = ⊥ ∧ IsClosed (L.range : Set Y) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ x : X, c * ‖x‖^2 ≤ ‖L x‖^2) ∧
    (∀ y : Y, (∃ (x : X) (s t : ℝ), L x + col false s + col true t = y) ↔
        inner ℝ yJ y = 0) ∧
    (∀ y : Y, (∃! z : X × ℝ, L z.1 + col true z.2 = y) ↔ inner ℝ yJ y = 0) ∧
    (L.range ⊔ (ℝ ∙ col false 1) ⊔ (ℝ ∙ col true 1) = (ℝ ∙ yJ)ᗮ) ∧
    IsClosed ((L.range ⊔ (ℝ ∙ col false 1) ⊔ (ℝ ∙ col true 1) : Submodule ℝ Y) : Set Y) ∧
    Module.finrank ℝ (L.rangeᗮ) = 2 ∧
    Module.finrank ℝ ((L.range ⊔ (ℝ ∙ col false 1) ⊔ (ℝ ∙ col true 1))ᗮ) = 1 ∧
    ∃ e : (X × ℝ) ≃L[ℝ] ↥((ℝ ∙ yJ)ᗮ),
      (∀ z : X × ℝ, (e z).val = L z.1 + col true z.2) ∧
      (∀ f : ↥((ℝ ∙ yJ)ᗮ), L (e.symm f).1 + col true (e.symm f).2 = f.val) ∧
      (∃ B : ℝ, 0 < B ∧ (∀ z, ‖e z‖ ≤ B * ‖z‖) ∧ (∀ f, ‖e.symm f‖ ≤ B * ‖f‖)) ∧
      ∀ f : ↥((ℝ ∙ yJ)ᗮ),
        let z := e.symm f
        let r := -(inner ℝ x₀ z.1 + z.2) / (‖x₀‖^2 + 2)
        ∀ (x : X) (s t : ℝ),
          (L x + col false s + col true t = f.val ∧ inner ℝ x₀ x + s + t = 0) ↔
            x = z.1 + r • x₀ ∧ s = r ∧ t = z.2 + r := by
  classical
  have hker : L.ker = ⊥ := by
    refine le_antisymm (fun x hx => ?_) bot_le
    change L x = 0 at hx
    change x = 0
    simpa using ((hiff x 0 0).1 (by simp [hx])).2
  let N := L.range
  let c := col true 1
  have hN : IsClosed (N : Set Y) := by
    have hanti : ∃ K, AntilipschitzWith K L := by
      rw [antilipschitzWith_iff_exists_mul_le_norm]
      refine ⟨Real.sqrt cL,Real.sqrt_pos.2 hcL,fun x => ?_⟩
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [mul_pow,Real.sq_sqrt hcL.le]
      exact hCoercive x
    obtain ⟨K,hK⟩ := hanti
    exact hK.isClosed_range L.uniformContinuous
  have hnn : Nᗮᗮ = N := by
    rw [Submodule.orthogonal_orthogonal_eq_closure,hN.submodule_topologicalClosure_eq]
  have hcNot : c ∉ N := by
    rintro ⟨x,hx⟩
    have he : L (-x) + col false 0 + col true 1 = 0 := by
      change L x = col true 1 at hx
      rw [map_neg,map_zero,add_zero,hx]; exact neg_add_cancel _
    exact zero_ne_one ((hiff (-x) 0 1).1 he).1

  let H : X × ℝ → Y := fun z => L z.1 + col true z.2
  have hi : Function.Injective H := by
    intro u v huv
    change L u.1 + col true u.2 = L v.1 + col true v.2 at huv
    have hz : L (u.1 - v.1) + col false 0 + col true (u.2 - v.2) = 0 := by
      rw [map_zero,add_zero,map_sub,map_sub]
      calc
        _ = (L u.1 + col true u.2) - (L v.1 + col true v.2) := by abel
        _ = 0 := sub_eq_zero.mpr huv
    obtain ⟨ht,hu⟩ := (hiff _ _ _).mp hz
    rw [zero_smul] at hu
    exact Prod.ext (sub_eq_zero.mp hu) (sub_eq_zero.mp ht.symm)
  let Ext : Submodule ℝ Y := N ⊔ (ℝ ∙ col false 1) ⊔ (ℝ ∙ col true 1)
  have hExtClosed : IsClosed (Ext : Set Y) :=
    Submodule.isClosed_sup_finiteDimensional (N ⊔ (ℝ ∙ col false 1)) (ℝ ∙ col true 1)
      (Submodule.isClosed_sup_finiteDimensional N (ℝ ∙ col false 1) hN)
  have hExtOrth : Extᗮ = ℝ ∙ yJ := by
    simpa only [Ext,N,← Submodule.inf_orthogonal] using hline
  have hRange : Ext = (ℝ ∙ yJ)ᗮ := by
    rw [← hExtOrth,Submodule.orthogonal_orthogonal_eq_closure,hExtClosed.submodule_topologicalClosure_eq]
  have hval (e : Bool) (s : ℝ) : col e s = s • col e 1 := by
    rw [← map_smul,smul_eq_mul,mul_one]
  have hanchor (y : Y) : y ∈ N ⊔ (ℝ ∙ c) ↔ ∃ z : X × ℝ, H z = y := by
    constructor
    · intro h
      obtain ⟨w,⟨x,rfl⟩,u,hu,rfl⟩ := Submodule.mem_sup.mp h
      obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hu
      exact ⟨(x,t),congrArg (fun u => L x + u) (hval true t)⟩
    · rintro ⟨z,rfl⟩
      exact Submodule.mem_sup.mpr ⟨L z.1,⟨z.1,rfl⟩,col true z.2,
        Submodule.mem_span_singleton.mpr ⟨z.2,(hval true z.2).symm⟩,rfl⟩
  have shift (x : X) (s t : ℝ) :
      H (x - s • x₀, t - s) = L x + col false s + col true t := by
    have hz := (hiff (s • x₀) s s).mpr ⟨rfl,rfl⟩
    change L (x - s • x₀) + col true (t - s) = _
    rw [map_sub,map_sub]
    calc
      _ = (L x + col false s + col true t) - (L (s • x₀) + col false s + col true s) := by abel
      _ = _ := by rw [hz,sub_zero]
  have hEq : Ext = N ⊔ (ℝ ∙ c) := by
    apply le_antisymm
    · refine sup_le (sup_le le_sup_left ?_) le_sup_right
      apply Submodule.span_le.mpr
      rintro y hy
      have h : y = col false 1 := hy
      rw [h]
      refine (hanchor (col false 1)).mpr ?_
      exact ⟨_,(shift 0 1 0).trans (by rw [map_zero,zero_add,map_zero,add_zero])⟩
    · exact sup_le (le_sup_left.trans le_sup_left) le_sup_right
  have hsol (y : Y) : (∃ z : X × ℝ, H z = y) ↔ inner ℝ yJ y = 0 := by
    rw [← hanchor,← hEq,hRange,Submodule.mem_orthogonal_singleton_iff_inner_right]
  have hunique (y : Y) : (∃! z : X × ℝ, H z = y) ↔ inner ℝ yJ y = 0 := by
    constructor
    · exact fun h => (hsol y).mp h.exists
    · intro h
      obtain ⟨z,hz⟩ := (hsol y).mpr h
      exact ⟨z,hz,fun z' hz' => hi (hz'.trans hz.symm)⟩
  have hasImage (y : Y) : (∃ (x : X) (s t : ℝ), L x + col false s + col true t = y) ↔
      inner ℝ yJ y = 0 := by
    constructor
    · rintro ⟨x,s,t,h⟩
      exact (hsol y).mp ⟨_,(shift x s t).trans h⟩
    · intro h
      obtain ⟨z,hz⟩ := (hsol y).mpr h
      exact ⟨z.1,0,z.2,by rw [map_zero,add_zero]; exact hz⟩
  have hline' : Nᗮ ⊓ (ℝ ∙ c)ᗮ = ℝ ∙ yJ := by
    rw [Submodule.inf_orthogonal,← hEq,hExtOrth]
  obtain ⟨v,hv,hcv⟩ : ∃ v ∈ Nᗮ, inner ℝ c v ≠ 0 := by
    by_contra! h
    apply hcNot
    rw [← hnn]
    exact fun z hz => by rw [real_inner_comm];exact h z hz
  have hJ : yJ ∈ Nᗮ ⊓ (ℝ ∙ c)ᗮ := by rw [hline']; exact Submodule.mem_span_singleton_self _
  have hJc := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hJ.2
  have hsplit (z : Y) (hz : z ∈ Nᗮ) :
      ∃ s : ℝ, s • yJ = z - (inner ℝ c z / inner ℝ c v) • v := by
    rw [← Submodule.mem_span_singleton, ← hline']
    refine ⟨(Nᗮ).sub_mem hz ((Nᗮ).smul_mem _ hv),Submodule.mem_orthogonal_singleton_iff_inner_right.mpr ?_⟩
    rw [inner_sub_right,real_inner_smul_right,div_mul_cancel₀ _ hcv,sub_self]
  have hRankTwo : Module.finrank ℝ (L.rangeᗮ) = 2 := by
    let G : (ℝ × ℝ) →ₗ[ℝ] Nᗮ :=
      { toFun := fun r => ⟨r.1 • yJ + r.2 • v, (Nᗮ).add_mem ((Nᗮ).smul_mem _ hJ.1) ((Nᗮ).smul_mem _ hv)⟩
        map_add' := by
          intro a b
          apply Subtype.ext
          change (a.1+b.1) • yJ + (a.2+b.2) • v = a.1 • yJ + a.2 • v + (b.1 • yJ + b.2 • v)
          rw [add_smul,add_smul]; abel
        map_smul' := by
          intro r a
          apply Subtype.ext
          change (r*a.1) • yJ + (r*a.2) • v = r • (a.1 • yJ + a.2 • v)
          rw [smul_add,smul_smul,smul_smul] }
    have hInj : Function.Injective G := by
      apply LinearMap.ker_eq_bot.mp
      rw [LinearMap.ker_eq_bot']
      rintro ⟨s,t⟩ hz
      have he : s • yJ + t • v = 0 := congrArg Subtype.val hz
      have ht : t = 0 := by
        have h := congrArg (fun z : Y => inner ℝ c z) he
        change inner ℝ c (s • yJ + t • v) = inner ℝ c 0 at h
        rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,hJc,
          mul_zero,zero_add,inner_zero_right] at h
        exact (mul_eq_zero.mp h).resolve_right hcv
      rw [ht,zero_smul,add_zero] at he
      exact Prod.ext ((smul_eq_zero.mp he).resolve_right hne) ht
    have hSurj : Function.Surjective G := by
      intro z
      obtain ⟨s,h⟩ := hsplit z.val z.property
      refine ⟨(s,inner ℝ c z.val / inner ℝ c v),Subtype.ext ?_⟩
      exact eq_sub_iff_add_eq.mp h
    let e := LinearEquiv.ofBijective G ⟨hInj,hSurj⟩
    simpa [Module.finrank_prod] using e.finrank_eq.symm

  have hRankOne : Module.finrank ℝ Extᗮ = 1 := by
    rw [hExtOrth,finrank_span_singleton hne]

  let Y₀ := (ℝ ∙ yJ)ᗮ
  letI : CompleteSpace Y₀ := (ℝ ∙ yJ).isClosed_orthogonal.completeSpace_coe
  let B : X × ℝ →L[ℝ] Y := L.comp (ContinuousLinearMap.fst ℝ X ℝ) +
    (col true).comp (ContinuousLinearMap.snd ℝ X ℝ)
  let A : X × ℝ →L[ℝ] Y₀ := B.codRestrict Y₀ (fun z =>
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr ((hsol (B z)).mp ⟨z,rfl⟩))
  have hAi : Function.Injective A := fun _ _ h => hi (congrArg Subtype.val h)
  have hAs : Function.Surjective A := by
    intro f
    obtain ⟨z,hz⟩ := (hsol f.val).mpr
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mp f.property)
    exact ⟨z,Subtype.ext hz⟩
  let E := ContinuousLinearEquiv.ofBijective A
    (LinearMap.ker_eq_bot.mpr hAi) (LinearMap.range_eq_top.mpr hAs)
  have he (f : Y₀) : H (E.symm f) = f.val :=
    congrArg Subtype.val (E.apply_symm_apply f)
  refine ⟨hker,hN,⟨cL,hcL,hCoercive⟩,hasImage,hunique,hRange,hExtClosed,hRankTwo,hRankOne,
    E,(fun _ => rfl),he,?_,?_⟩
  · refine ⟨‖E.toContinuousLinearMap‖ + ‖E.symm.toContinuousLinearMap‖ + 1,by positivity,?_,?_⟩
    · intro z
      exact (E.toContinuousLinearMap.le_opNorm z).trans (mul_le_mul_of_nonneg_right
        (by linarith [norm_nonneg E.symm.toContinuousLinearMap]) (norm_nonneg z))
    · intro f
      exact (E.symm.toContinuousLinearMap.le_opNorm f).trans (mul_le_mul_of_nonneg_right
        (by linarith [norm_nonneg E.toContinuousLinearMap]) (norm_nonneg f))
  · intro f z r x s t
    have horth (a : ℝ) :
        inner ℝ x₀ (z.1 + a • x₀) + a + (z.2 + a) = 0 ↔ a = r := by
      dsimp only [r]
      rw [eq_div_iff (show ‖x₀‖^2 + 2 ≠ 0 by positivity),
        inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
      constructor <;> intro h <;> linarith only [h]
    constructor
    · rintro ⟨h,hx⟩
      have hsame : (x - s • x₀,t - s) = z := hi ((shift x s t).trans (h.trans (he f).symm))
      have hx₁ : x = z.1 + s • x₀ := sub_eq_iff_eq_add.mp (congrArg Prod.fst hsame)
      have ht : t = z.2 + s := sub_eq_iff_eq_add.mp (congrArg Prod.snd hsame)
      rw [hx₁,ht] at hx
      have hs := (horth s).mp hx
      rw [hs] at hx₁ ht
      exact ⟨hx₁,hs,ht⟩
    · rintro ⟨hx,hs,ht⟩
      rw [hx,hs,ht]
      refine ⟨?_,(horth r).mpr rfl⟩
      rw [← shift,add_sub_cancel_right,add_sub_cancel_right]
      exact he f

theorem the_same_actual_low_scalar_and_its_extension_have_closed_ranges_and_the_exact_two_and_one_defects :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S₀ : ASDSetup.Raw.{u} disk ν omega) (ell : ℕ) (z₀ : Circle),
  0 < (ν : ℝ) → (ν : ℝ) * omega = (ell : ℝ) → 0 < omega → omega < 1 / 2 →
  S₀.BoundaryIsFlat →
  (∀ e : Bool,
    ∃ (β : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (R : ℝ),
      ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
        (fun z : TangentBundle (𝓡 1) Circle => β z.proj z.2) ∧ 0 < R ∧
      NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e) (S₀.boundary e).val omega β R) →
  ∃ C M : ℝ, 0 < C ∧ 0 < M ∧
  ∀ (S : ASDSetup.Raw.{u} disk ν omega), S.boundary = S₀.boundary →
  (∀ e, 8 * S.delta e * C < 1) → (∀ e, 2 * S.delta e ^ 2 * M ^ 2 ≤ 1) →
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let b := ASDDomains.coefficientBasis;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad →L[ℝ] ad;
  let TanMap := Model 4 →L[ℝ] Model 4;
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj a).symmL ℝ q))) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  let μ := S.measure;
  let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let height := KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm.actualCompletedHeight disk;
  let domain := {z : UnitS3 × Completion.PositiveTime | 1 < z.2.val};
  let R := fun e : Bool => (Subtype.val : P → Completion.Ambient disk) ⁻¹' (endMap e '' domain);
  let χ := fun (e : Bool) (q : P) => @ite ℝ (q ∈ R e) (Classical.propDecidable _)
    (Real.smoothTransition (height q.val - 2)) 0;
  let T := ASDAdjoint.CovariantTensor E 0;
  let coef := fun (v : T) (q : P) =>
    (CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g q b (v q) : Z);
  let φ := S.weight;
  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
  let coreJet := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2;
  let Native := fun k => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 k;
  let Jet := fun k => ASDDomains.JetSpace μ 0 k;
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
  ∀ (X : Submodule ℝ (Jet 2)) (Y : Submodule ℝ (Jet 0)),
    (X : Set (Jet 2)) = Native 2 → (Y : Set (Jet 0)) = Native 0 →
  let zeroY := fun (y : Y) => y.val.ofLp 0;
  ∀ (β : ASDAdjoint.CovariantTensor E 1),
  let A := ASDAdjoint.addToConnection E Aref β;
  ∀ (DA : ASDAdjoint.NativeAdjointConnection E J A)
    (aH : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 S.order),
  ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 S.order φ aH β →
  ∀ j : T,
    CovariantSobolev.SmoothTensor ad j → ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 j →
    (∀ q : P, ‖j q 0‖ = 1) →
    (∀ (q : P) (v : Tan q) (s : E.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (Dref.val (fun p => j p 0) q v) s =
        ASDAdjoint.AdjointFiber.toEnd _ (j q 0) (ASDAdjoint.AdjointFiber.toEnd _ (β q ![v]) s) -
        ASDAdjoint.AdjointFiber.toEnd _ (β q ![v]) (ASDAdjoint.AdjointFiber.toEnd _ (j q 0) s)) →
  let Δ := scalarNativeDeltaCore E J g A DA;
  ∀ c₀ : ASDLinearization.ScalarCore E J S.atlas g μ S.reference Dref S.order,
    c₀.val.val = (fun q : P => φ q • j q) →
  ∀ L : X →L[ℝ] Y,
    (∀ (a : Core) (x : X), x.val = coreJet a → ∀ᵐ q : P ∂μ,
      zeroY (L x) q = (φ q)⁻¹ • coef (Δ (fun p => φ p • a.val.val p)) q) →
  ∃ (col : Bool → ℝ →L[ℝ] Y) (yJ : Y),
    (∀ e, ∀ᵐ q : P ∂μ, zeroY (col e 1) q =
      (φ q)⁻¹ • coef (Δ (fun p => χ e p • j p)) q) ∧
    (∀ᵐ p : P ∂μ, zeroY yJ p = φ p • coef j p) ∧
    ‖yJ‖ ^ 2 = (∫ p : P, φ p ^ 2 ∂μ) ∧ yJ ≠ 0 ∧
    (L.rangeᗮ ⊓ (ℝ ∙ col false 1)ᗮ ⊓ (ℝ ∙ col true 1)ᗮ = ℝ ∙ yJ) ∧
    L.ker = ⊥ ∧ IsClosed (L.range : Set Y) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ x : X, c * ‖x‖^2 ≤ ‖L x‖^2) ∧
    (∀ y : Y, (∃ (x : X) (s t : ℝ), L x + col false s + col true t = y) ↔
        inner ℝ yJ y = 0) ∧
    (∀ y : Y, (∃! z : X × ℝ, L z.1 + col true z.2 = y) ↔ inner ℝ yJ y = 0) ∧
    (L.range ⊔ (ℝ ∙ col false 1) ⊔ (ℝ ∙ col true 1) = (ℝ ∙ yJ)ᗮ) ∧
    IsClosed ((L.range ⊔ (ℝ ∙ col false 1) ⊔ (ℝ ∙ col true 1) : Submodule ℝ Y) : Set Y) ∧
    Module.finrank ℝ (L.rangeᗮ) = 2 ∧
    Module.finrank ℝ ((L.range ⊔ (ℝ ∙ col false 1) ⊔ (ℝ ∙ col true 1))ᗮ) = 1 ∧
  ∃ (c : Core) (x₀ : X),
    c.val.val = (fun q => (φ q)⁻¹ • ((1 - χ false q - χ true q) • j q)) ∧
    (∃ Kc : Set (Completion.Ambient disk), IsCompact Kc ∧ ∀ q : P, q.val ∉ Kc → c.val.val q = 0) ∧
    x₀.val = coreJet c ∧
    (∀ (x : X) (s t : ℝ), L x + col false s + col true t = 0 ↔ s = t ∧ x = s • x₀) ∧
    ∃ e : (X × ℝ) ≃L[ℝ] ↥((ℝ ∙ yJ)ᗮ),
      (∀ z : X × ℝ, (e z).val = L z.1 + col true z.2) ∧
      (∀ f : ↥((ℝ ∙ yJ)ᗮ), L (e.symm f).1 + col true (e.symm f).2 = f.val) ∧
      (∃ B : ℝ, 0 < B ∧ (∀ z, ‖e z‖ ≤ B * ‖z‖) ∧ (∀ f, ‖e.symm f‖ ≤ B * ‖f‖)) ∧
      ∀ f : ↥((ℝ ∙ yJ)ᗮ),
        let z := e.symm f
        let r := -(inner ℝ x₀ z.1 + z.2) / (‖x₀‖^2 + 2)
        ∀ (x : X) (s t : ℝ),
          (L x + col false s + col true t = f.val ∧ inner ℝ x₀ x + s + t = 0) ↔
            x = z.1 + r • x₀ ∧ s = r ∧ t = z.2 + r := by
  classical
  intro K disk ν omega S₀ ell z₀ hν he ho hu hflat hcollar
  refine Exists.elim (KnotHolonomy.ProofExecution20261113.OriginalExtendedScalarKernelIsItsActualSingleAxis.the_same_actual_extension_has_precisely_the_compact_axis_and_weighted_annihilator
      S₀ ell z₀ hν he ho hu hflat hcollar) ?_
  intro C hCP
  refine Exists.elim (OriginalActualReferenceHasItsSameGlobalZeroSlotControl.the_same_actual_weighted_reference_controls_the_global_zero_slot_by_the_body_and_forcing
      S₀ ell z₀ hν he hcollar) ?_
  intro M hMP
  refine ⟨C,M,hCP.1,hMP.1,?_⟩
  intro S hs hgap hsmall G P
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  intro E J g Aref Dref b ad hS Adj Tan AdjMap TanMap hAdj hTan μ Z
  have hFrames := fun a : P =>
    And.intro (hAdj a) (And.intro ((bothDirectionsOfTheSameFrame ad Adj a).mp (hAdj a))
      (And.intro ((bothDirectionsOfTheSameFrame (Model 4) Tan a).mpr (hTan a)) (hTan a)))
  have hFlat : S.BoundaryIsFlat := by
    intro e
    rw [hs]
    exact hflat e
  letI : BorelSpace P := ⟨rfl⟩
  intro endMap height domain R χ T coef φ Core coreJet Native Jet hWeight X Y hX hY zeroY β A DA aH hAWeighted j hj hOrb hj0 hCom Δ
  intro c₀ hc₀ L hL
  refine Exists.elim (hCP.2 S hs hgap hS hAdj hTan hWeight X Y hX hY β DA aH hAWeighted j hj hOrb hj0 hCom c₀ hc₀ L hL) ?_
  intro col hpcol
  refine Exists.elim hpcol ?_
  intro yJ hupp
  refine Exists.elim (hupp.2.2.2.2.2) ?_
  intro cAxis hxc
  refine Exists.elim hxc ?_
  intro x₀ hx₀
  have hiff := hx₀.2.2.2
  have cx : IsClosed (X : Set (Jet 2)) := by rw [hX]; exact isClosed_closure
  have cy : IsClosed (Y : Set (Jet 0)) := by rw [hY]; exact isClosed_closure
  letI : CompleteSpace X := cx.completeSpace_coe
  letI : CompleteSpace Y := cy.completeSpace_coe
  have hνNat : 0 < ν := by exact_mod_cast hν
  let JY : Y →L[ℝ] Lp Z 2 μ := originalJetComponent μ Y.subtypeL (0 : Fin 1)
  refine Exists.elim (OriginalReferenceScalarHasBothCompleteNativeTails.the_same_actual_scalar_reference_controls_every_native_slot_on_both_full_tails
      S hS hνNat hWeight hFrames X Y hX hY β DA aH hAWeighted L hL) ?_
  intro Nref hRefK
  refine Exists.elim hRefK ?_
  intro Kc hRf
  have hReadR := hRf.2.2.1
  refine Exists.elim (hRf.2.2.2) ?_
  intro W hTW
  refine Exists.elim (hMP.2 S hs hS hAdj hTan hWeight hFlat hsmall X hX Nref hReadR) ?_
  intro J₀ hJcore
  refine Exists.elim (hJcore.2.2) ?_
  intro C₀ hCbase
  refine Exists.elim (OriginalTrueEndsScalarBodyHasItsActualCompactError.the_actual_scalar_body_has_the_same_native_reference_and_a_compact_defect
      S hS hAdj hTan hWeight X Y hX hY Nref hReadR) ?_
  intro N0 hpQ
  refine Exists.elim hpQ ?_
  intro Q hpT
  refine Exists.elim hpT ?_
  intro T₀ hpErr
  refine Exists.elim hpErr ?_
  intro Err hBodyRaw
  have hBody := hBodyRaw.2.2.2.2.2.2
  have hDecomp := hRf.1
  have hJY := hBodyRaw.2.1
  have hJ₀ := hJcore.1
  have hCompact := hRf.2.1
  have hE := hBodyRaw.2.2.2.1
  have hW := hTW.1
  have hC₀ := hCbase.1
  have hZero := hCbase.2
  have hTail := hTW.2
  let em := fun e : Bool => ASDGeometry.openEndMap (d := disk) e
  let F₂ := fun e => em e '' {z : UnitS3 × Completion.PositiveTime | (2 : ℝ) ≤ z.2.val}
  let Tail : Set P := Subtype.val ⁻¹' (F₂ false ∪ F₂ true)
  let tailMass := fun (x : X) => ∑ j : Fin 3, ∫ p in Tail, ‖x.val.ofLp j p‖^2 ∂μ

  let F₀ := Lp Z 2 μ
  let U₀ : X →L[ℝ] F₀ × F₀ := J₀.prod Kc
  have hU₀ : IsCompactOperator U₀ := by
    let i₀ : F₀ →L[ℝ] F₀ × F₀ := ContinuousLinearMap.inl ℝ F₀ F₀
    let i₁ : F₀ →L[ℝ] F₀ × F₀ := ContinuousLinearMap.inr ℝ F₀ F₀
    have hu : U₀ = i₀.comp J₀ + i₁.comp Kc := by
      apply ContinuousLinearMap.ext
      intro x
      change (J₀ x, Kc x) = (J₀ x + 0, 0 + Kc x)
      rw [add_zero, zero_add]
    rw [hu]
    exact (hJ₀.clm_comp i₀).add (hCompact.clm_comp i₁)
  let U₃ : X →L[ℝ] X × F₀ × F₀ := Err.prod U₀
  have hU₃ : IsCompactOperator U₃ := by
    let i₀ : X →L[ℝ] X × F₀ × F₀ := ContinuousLinearMap.inl ℝ X (F₀ × F₀)
    let i₁ : F₀ × F₀ →L[ℝ] X × F₀ × F₀ := ContinuousLinearMap.inr ℝ X (F₀ × F₀)
    have hu : U₃ = i₀.comp Err + i₁.comp U₀ := by
      apply ContinuousLinearMap.ext
      intro x
      change (Err x, U₀ x) = (Err x + 0, 0 + U₀ x)
      rw [add_zero, zero_add]
    rw [hu]
    exact (hE.clm_comp i₀).add (hU₀.clm_comp i₁)
  let A₃ (x : X) := ‖L x‖^2 + ‖U₃ x‖^2
  have hN₃ (x : X) : ‖Nref x‖ ^ 2 ≤ 2 * A₃ x := by
    have hs : Nref x = JY (L x) - Kc x :=
      eq_sub_iff_add_eq.mpr (congrArg (fun T : X →L[ℝ] F₀ => T x) hDecomp).symm
    have hN : ‖Nref x‖ ≤ ‖L x‖ + ‖U₃ x‖ := by
      rw [hs]
      apply (norm_sub_le _ _).trans
      rw [show ‖JY (L x)‖ = ‖L x‖ from hJY _]
      exact add_le_add le_rfl (show ‖Kc x‖ ≤ ‖U₃ x‖ by
        change ‖Kc x‖ ≤ ‖(Err x,J₀ x,Kc x)‖
        rw [Prod.norm_def,Prod.norm_def]
        exact le_trans (le_max_right _ _) (le_max_right _ _))
    unfold A₃
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hN 2,sq_nonneg (‖L x‖ - ‖U₃ x‖)]
  have hUntilTail (x : X) :
      ‖x‖^2 ≤ (4*‖T₀‖^2+2) * A₃ x + tailMass x := by
    have he : ‖Err x‖ ≤ ‖U₃ x‖ := by
      change ‖Err x‖ ≤ ‖(Err x,U₀ x)‖
      rw [Prod.norm_def]; exact le_max_left _ _
    have hu : ‖Err x‖^2 ≤ A₃ x :=
      le_trans (pow_le_pow_left₀ (norm_nonneg _) he 2) (le_add_of_nonneg_left (sq_nonneg _))
    refine (hBody x).trans (add_le_add ?_ le_rfl)
    linarith only [hu,mul_le_mul_of_nonneg_left (hN₃ x) (sq_nonneg ‖T₀‖)]
  let A₄ : ℝ := 4*‖T₀‖^2+2+W*(3*C₀+2)
  have ha₄ : 0 < A₄ := by unfold A₄; positivity
  have hmain (a : Core) (x : X) (ha : x.val = coreJet a) : ‖x‖^2 ≤ A₄*A₃ x := by
    have hu : ‖J₀ x‖^2 ≤ A₃ x := by
      refine le_trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (le_add_of_nonneg_left (sq_nonneg _))
      change ‖J₀ x‖ ≤ ‖(Err x,J₀ x,Kc x)‖
      rw [Prod.norm_def,Prod.norm_def]
      exact (le_max_left _ _).trans (le_max_right _ _)
    have h0 : ‖x.val.ofLp 0‖ ^ 2 ≤ 3*C₀*A₃ x :=
      (hZero x).trans (by nlinarith only [mul_le_mul_of_nonneg_left (add_le_add (hN₃ x) hu) hC₀.le])
    have hlow : ‖x.val.ofLp 0‖ ^ 2 + ‖Nref x‖ ^ 2 ≤ (3*C₀+2)*A₃ x := by
      rw [add_mul]; exact add_le_add h0 (hN₃ x)
    have he := (hUntilTail x).trans (add_le_add le_rfl ((hTail a x ha).trans (mul_le_mul_of_nonneg_left hlow hW.le)))
    unfold A₄; rw [add_mul,mul_assoc W]; exact he
  have hbound (x : X) : ‖x‖^2 ≤ A₄*A₃ x := by
    let encX : X ≃ₜ ASDDomains.Sobolev E J S.atlas g μ Aref Dref 0 2 := Homeomorph.setCongr hX
    have hdense := original_core_dense_in_carrier E J S.atlas g μ Aref Dref 0 2 X encX
    refine closure_minimal ?_ (isClosed_le (f := fun x : X => ‖x‖^2)
      (g := fun x => A₄ * (‖L x‖^2 + ‖U₃ x‖^2)) (by fun_prop) (by fun_prop)) (hdense x)
    rintro _ ⟨a,rfl⟩
    exact hmain a (encX.symm (ASDDomains.ofCore E J S.atlas g μ Aref Dref 0 2 a)) rfl
  have hzero (x : X) (hx : L x = 0) : x = 0 := by
    simpa using ((hiff x 0 0).1 (by simp only [map_zero,add_zero]; exact hx)).2
  refine Exists.elim (OriginalScalarASDHodgeCoercivityFromItsActualCompactRestriction.the_same_scalar_hodge_graph_has_its_coercive_weak_inverse
      X X Y _ (ContinuousLinearMap.id ℝ X) L U₃ 1 A₄ zero_lt_one ha₄ hU₃ hzero
      (fun x => by rw [one_mul]; exact le_add_of_nonneg_left (sq_nonneg _)) hbound) ?_
  intro cL hP
  have hsolve :=
    solveOnAnchoredSlice L col yJ x₀ hupp.2.2.2.1 hupp.2.2.2.2.1 hiff cL hP.1 hP.2.1
  exact ⟨col,yJ,hupp.1,hupp.2.1,hupp.2.2.1,hupp.2.2.2.1,hupp.2.2.2.2.1,
    hsolve.1,hsolve.2.1,hsolve.2.2.1,hsolve.2.2.2.1,hsolve.2.2.2.2.1,
    hsolve.2.2.2.2.2.1,hsolve.2.2.2.2.2.2.1,hsolve.2.2.2.2.2.2.2.1,
    hsolve.2.2.2.2.2.2.2.2.1,cAxis,x₀,hx₀.1,hx₀.2.1,hx₀.2.2.1,hiff,
    hsolve.2.2.2.2.2.2.2.2.2⟩

end KnotHolonomy.ProofExecution20261113.OriginalBothScalarRangesHaveTheirExactClosedDefects

end

attribute [local instance high] actualScalarClosureBorel127
