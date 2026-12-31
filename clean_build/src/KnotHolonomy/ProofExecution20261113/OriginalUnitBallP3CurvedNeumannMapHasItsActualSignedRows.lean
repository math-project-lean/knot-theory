import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3SecondJetsHaveTheirActualForwardGreenTrace
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3NeumannMapHasItsActualTwoSidedInverse
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3WeakJetsHaveTheirActualTraceExtension

noncomputable section
open Filter Set MeasureTheory Function Matrix
open scoped _root_.Topology MeasureTheory ContDiff BigOperators ENNReal NNReal InnerProductSpace Classical

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 150000
set_option maxSynthPendingDepth 4

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3CurvedNeumannMapHasItsActualSignedRows

open private trace_eq_of_first from KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3WeakJetsHaveTheirActualTraceExtension
open private boundary_value_test_ext from KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3NeumannMapHasItsActualTwoSidedInverse
open private green_formula_rearranged from KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3NeumannMapHasItsActualTwoSidedInverse
open private boundary_integral_eq_of_tests from KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3NeumannMapHasItsActualTwoSidedInverse

private abbrev E4 := S4StereographicMetric.E4
private abbrev V := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel
private abbrev S := ↥(Metric.sphere (0 : E4) 1)
private abbrev σ : Measure S := (volume : Measure E4).toSphere
private abbrev B := Metric.ball (0 : E4) 1
private abbrev μ : Measure E4 := (volume : Measure E4).restrict B
private abbrev b := S4StereographicMetric.basis
private abbrev U := Lp V 3 μ
private abbrev B₀ := Lp V 3 σ
private abbrev B₁ := Lp V 3 (σ.prod σ)
private abbrev FirstJets := U × (Fin 4 → U)
private abbrev Jets := U × ((Fin 4 → U) × (Fin 4 → Fin 4 → U))
private abbrev M4 := Matrix (Fin 4) (Fin 4) ℝ

local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

private abbrev gap (h : S → V) (q : S × S) :=
  ((Real.arccos (inner ℝ (q.1 : E4) (q.2 : E4))) ^ (5 / 3 : ℝ))⁻¹ • (h q.2 - h q.1)

private abbrev weakSlot (f g : U) (i : Fin 4) : Prop :=
  ∀ (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
    (∫ x : E4, ψ x • g x ∂μ) = -(∫ x : E4, fderiv ℝ ψ x (b i) • f x ∂μ)

private abbrev weak (a : FirstJets) : Prop :=
  ∀ (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
    ∀ i : Fin 4, (∫ x : E4, ψ x • a.2 i x ∂μ) =
      -(∫ x : E4, fderiv ℝ ψ x (b i) • a.1 x ∂μ)

private abbrev agrees (F : E4 → V) (a : FirstJets) : Prop :=
  (fun x : E4 => a.1 x) =ᵐ[μ] F ∧
    ∀ i : Fin 4, (fun x : E4 => a.2 i x) =ᵐ[μ] (fun x : E4 => fderiv ℝ F x (b i))

private theorem weak_rows (a : FirstJets) :
    weak a ↔ ∀ i : Fin 4, weakSlot a.1 (a.2 i) i := by
  exact ⟨fun h i ψ hs hc hb => h ψ hs hc hb i, fun h ψ hs hc hb i => h i ψ hs hc hb⟩

private theorem signed_flat_boundary
    (Trace : Submodule ℝ (B₀ × B₁)) (W : Submodule ℝ Jets)
    (hTrace : (Trace : Set (B₀ × B₁)) =
      {a | (fun q : S × S => a.2 q) =ᵐ[σ.prod σ] gap (fun x : S => a.1 x)})
    (hComplete : CompleteSpace Trace)
    (hW : (W : Set Jets) = {a | weak (a.1, a.2.1) ∧ ∀ i : Fin 4, weak (a.2.1 i, a.2.2 i)})
    (avg : W →L[ℝ] V) (defect : (U × Trace) →L[ℝ] V)
    (X : Submodule ℝ FirstJets) (tr : X →L[ℝ] Trace)
    (grad : LinearMap.ker avg.toLinearMap →L[ℝ] (Fin 4 → X))
    (hX : (X : Set FirstJets) = {a | weak a})
    (hTr : ∀ (F : E4 → V) (a : X), ContDiff ℝ ∞ F → HasCompactSupport F → agrees F a.val →
      (fun x : S => (tr a).val.1 x) =ᵐ[σ] (fun x : S => F (x : E4)))
    (hGrad : ∀ (a : LinearMap.ker avg.toLinearMap) (j : Fin 4),
      (grad a j).val = (a.val.val.2.1 j, a.val.val.2.2 j))
    (L : LinearMap.ker avg.toLinearMap →L[ℝ] LinearMap.ker defect.toLinearMap)
    (hLap : ∀ a : LinearMap.ker avg.toLinearMap,
      (L a).val.1 = ∑ i : Fin 4, a.val.val.2.2 i i)
    (hGreen : ∀ (a : LinearMap.ker avg.toLinearMap) (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ →
      (∑ i : Fin 4, ∫ x : E4, fderiv ℝ ψ x (b i) • a.val.val.2.1 i x ∂μ) =
        -(∫ x : E4, ψ x • (L a).val.1 x ∂μ) -
          (∫ θ : S, ψ (θ : E4) • (L a).val.2.val.1 θ ∂σ)) :
    ∀ a : LinearMap.ker avg.toLinearMap,
      (fun θ : S => (L a).val.2.val.1 θ) =ᵐ[σ]
        (fun θ : S => -(∑ i : Fin 4, (θ : E4) i • (tr (grad a i)).val.1 θ)) := by
  have hWCurried : (W : Set Jets) = {a | (∀ i : Fin 4, weakSlot a.1 (a.2.1 i) i) ∧
      (∀ i j : Fin 4, weakSlot (a.2.1 i) (a.2.2 i j) j)} := by
    rw [hW]
    exact Set.ext fun a => and_congr (weak_rows (a.1, a.2.1))
      (forall_congr' fun i => weak_rows (a.2.1 i, a.2.2 i))
  obtain ⟨Xraw, trRaw, gradRaw, Lraw, hXRaw, hTrRaw, hGradRaw, hLapRaw, hBoundaryRaw, _, hGreenRaw⟩ :=
    OriginalUnitBallP3SecondJetsHaveTheirActualForwardGreenTrace.the_same_unit_ball_p3_second_jets_have_their_actual_forward_green_trace
      Trace W hTrace hComplete hWCurried
  have hXSame : Xraw = X := by
    apply SetLike.coe_injective
    rw [hXRaw, hX]
    exact Set.ext fun a => (weak_rows a).symm
  subst Xraw
  obtain ⟨Xcanon, hXCanon, trCanon, _, _, _, _, _, _, hUnique⟩ :=
    OriginalUnitBallP3WeakJetsHaveTheirActualTraceExtension.the_same_unit_ball_p3_weak_jets_have_their_actual_trace_extension
      Trace hTrace hComplete
  have hXCanonical : Xcanon = X := SetLike.coe_injective (hXCanon.trans hX.symm)
  subst Xcanon
  have hTrSame : trRaw = tr :=
    (hUnique trRaw (fun F a hs hc h => hTrRaw F a hs hc h.1 h.2)).trans (hUnique tr hTr).symm
  have hSameGrad (a : LinearMap.ker avg.toLinearMap) (i : Fin 4) : gradRaw a.val i = grad a i :=
    Subtype.ext ((hGradRaw a.val i).trans (hGrad a i).symm)
  intro a
  have hFirst : (L a).val.2.val.1 = (Lraw a.val).2.val.1 := by
    apply boundary_value_test_ext
    intro ψ hψ
    have h := (hGreen a ψ hψ).symm.trans (green_formula_rearranged (hGreenRaw a.val ψ hψ))
    rw [hLap a, hLapRaw a.val] at h
    exact boundary_integral_eq_of_tests h
  have hPair : (L a).val.2 = (Lraw a.val).2 :=
    trace_eq_of_first hTrace _ _ (Eventually.of_forall fun θ =>
      congrArg (fun f : B₀ => f θ) hFirst)
  have hBoundarySlots :
      (fun θ : S => (L a).val.2.val.1 θ) =ᵐ[σ] (fun θ : S => (Lraw a.val).2.val.1 θ) :=
    Eventually.of_forall fun θ => congrArg (fun t : Trace => t.val.1 θ) hPair
  refine hBoundarySlots.trans ((hBoundaryRaw a.val).trans ?_)
  apply Eventually.of_forall
  intro θ
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro i _
  have hSameTraceValue : trRaw (gradRaw a.val i) = tr (grad a i) :=
    (congrArg (fun T : X →L[ℝ] Trace => T (gradRaw a.val i)) hTrSame).trans
      (congrArg tr (hSameGrad a i))
  exact congrArg (fun t : Trace => (θ : E4) i • t.val.1 θ) hSameTraceValue

private theorem sum_identity_matrix (w : Fin 4 → Fin 4 → V) :
    (∑ i : Fin 4, ∑ j : Fin 4, (1 : M4) i j • w i j) = ∑ i : Fin 4, w i i := by
  apply Finset.sum_congr rfl
  intro i _
  calc
    (∑ j : Fin 4, (1 : M4) i j • w i j) = (1 : M4) i i • w i i := by
      apply Finset.sum_eq_single i
      · intro j _ hji
        rw [Matrix.one_apply_ne hji.symm, zero_smul]
      · simp
    _ = _ := by rw [Matrix.one_apply_eq, one_smul]

private theorem cancel_bulk_identity (g dg : M4)
    (u : Fin 4 → V) (w : Fin 4 → Fin 4 → V) (br : V) :
    ((∑ i : Fin 4, w i i) + br) +
        (∑ i : Fin 4, ∑ j : Fin 4, (dg i j • u j + (g - 1) i j • w j i)) =
      (∑ i : Fin 4, ∑ j : Fin 4, (dg i j • u j + g i j • w j i)) + br := by
  have hEntry (i j : Fin 4) :
      dg i j • u j + (g - 1) i j • w j i =
        (dg i j • u j + g i j • w j i) - (1 : M4) i j • w j i := by
    rw [Matrix.sub_apply, sub_smul, add_sub_assoc]
  simp only [hEntry, Finset.sum_sub_distrib, sum_identity_matrix (fun i j => w j i)]
  abel

private theorem cancel_boundary_identity (g : M4) (x : E4) (v : Fin 4 → V) :
    -(∑ i : Fin 4, x i • v i) +
      -(∑ i : Fin 4, ∑ j : Fin 4, (x i * (g - 1) i j) • v j) =
      -(∑ i : Fin 4, ∑ j : Fin 4, (x i * g i j) • v j) := by
  have hI : (∑ i : Fin 4, ∑ j : Fin 4, (x i * (1 : M4) i j) • v j) =
      ∑ i : Fin 4, x i • v i := by
    calc
      _ = ∑ i : Fin 4, ∑ j : Fin 4, (1 : M4) i j • (x i • v j) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [mul_comm (x i), mul_smul]
      _ = _ := sum_identity_matrix (fun i j => x i • v j)
  simp only [Matrix.sub_apply, mul_sub, sub_smul, Finset.sum_sub_distrib, hI]
  abel

private theorem lp_add_three_ae {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f g h : Lp V 3 ν} {F G H : α → V}
    (hf : (fun x : α => f x) =ᵐ[ν] F)
    (hg : (fun x : α => g x) =ᵐ[ν] G)
    (hh : (fun x : α => h x) =ᵐ[ν] H) :
    (fun x : α => (f + g + h) x) =ᵐ[ν] (fun x => (F x + G x) + H x) :=
  (Lp.coeFn_add (f + g) h).trans (((Lp.coeFn_add f g).trans (hf.add hg)).add hh)

private theorem add_signed_boundary_rows (g : M4) (x : E4) (v : Fin 4 → V) :
    (-(∑ i : Fin 4, x i • v i) + 0) +
      -(∑ i : Fin 4, ∑ j : Fin 4, (x i * (g - 1) i j) • v j) =
      -(∑ i : Fin 4, ∑ j : Fin 4, (x i * g i j) • v j) := by
  rw [add_zero]
  exact cancel_boundary_identity g x v

theorem the_same_unit_ball_p3_curved_neumann_map_has_its_actual_signed_rows :
  let E4 := S4StereographicMetric.E4
  let V := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel
  let S := ↥(Metric.sphere (0 : E4) 1)
  let σ : Measure S := (volume : Measure E4).toSphere
  let B := Metric.ball (0 : E4) 1
  let μ := (volume : Measure E4).restrict B
  let b := S4StereographicMetric.basis
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  let U := Lp V 3 μ
  let B₀ := Lp V 3 σ
  let B₁ := Lp V 3 (σ.prod σ)
  let dS := fun (x y : S) => Real.arccos (inner ℝ (x : E4) (y : E4))
  let gap := fun (h : S → V) (q : S × S) =>
    ((dS q.1 q.2) ^ (5 / 3 : ℝ))⁻¹ • (h q.2 - h q.1)
  let weak := fun (a : U × (Fin 4 → U)) =>
    ∀ (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
      ∀ i : Fin 4, (∫ x : E4, ψ x • a.2 i x ∂μ) =
        -(∫ x : E4, (fderiv ℝ ψ x (b i)) • a.1 x ∂μ)
  let agrees := fun (F : E4 → V) (a : U × (Fin 4 → U)) =>
    (fun x : E4 => a.1 x) =ᵐ[μ] F ∧
    ∀ i : Fin 4, (fun x : E4 => a.2 i x) =ᵐ[μ] (fun x : E4 => fderiv ℝ F x (b i))
  let Jets := U × ((Fin 4 → U) × (Fin 4 → Fin 4 → U))
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  let bracket := KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.originalModelCommutatorBilinear
  ∀ (Trace : Submodule ℝ (B₀ × B₁)) (W : Submodule ℝ Jets),
    (Trace : Set (B₀ × B₁)) =
      {a | (fun q : S × S => a.2 q) =ᵐ[σ.prod σ] gap (fun x : S => a.1 x)} →
    CompleteSpace Trace →
    (W : Set Jets) = {a | weak (a.1, a.2.1) ∧ ∀ i : Fin 4, weak (a.2.1 i, a.2.2 i)} →
    let Data := U × Trace
    ∀ (avg : W →L[ℝ] V) (defect : Data →L[ℝ] V),
      (∀ y : Data, defect y = (∫ x : E4, y.1 x ∂μ) + (∫ x : S, y.2.val.1 x ∂σ)) →
      let Wa := LinearMap.ker avg.toLinearMap
      let Ya := LinearMap.ker defect.toLinearMap
      ∀ (X : Submodule ℝ (U × (Fin 4 → U))) (tr : X →L[ℝ] Trace) (grad : Wa →L[ℝ] (Fin 4 → X)),
        (X : Set (U × (Fin 4 → U))) = {a | weak a} →
        (∀ (F : E4 → V) (a : X), ContDiff ℝ ∞ F → HasCompactSupport F → agrees F a.val →
          (fun x : S => (tr a).val.1 x) =ᵐ[σ] (fun x : S => F (x : E4))) →
        (∀ (a : Wa) (j : Fin 4), (grad a j).val = (a.val.val.2.1 j, a.val.val.2.2 j)) →
        ∀ (L : Wa →L[ℝ] Ya),
          (∀ a : Wa, (L a).val.1 = ∑ i : Fin 4, a.val.val.2.2 i i) →
          (∀ a : Wa, ∀ ψ : E4 → ℝ, ContDiff ℝ ∞ ψ →
            (∑ i : Fin 4, ∫ x : E4, (fderiv ℝ ψ x (b i)) • a.val.val.2.1 i x ∂μ) =
              -(∫ x : E4, ψ x • (L a).val.1 x ∂μ) -
                (∫ θ : S, ψ (θ : E4) • (L a).val.2.val.1 θ ∂σ)) →
          ∀ (G : E4 → Matrix (Fin 4) (Fin 4) ℝ),
            (∀ i j, ContDiff ℝ ∞ (fun x => G x i j)) →
            let Dg := fun x : E4 => G x - (1 : Matrix (Fin 4) (Fin 4) ℝ)
            ∀ (E Pa : Wa →L[ℝ] Ya) (c : Fin 4 → Lp V 4 μ),
              let R := fun (a : Wa) (x : E4) =>
                ∑ i : Fin 4, bracket (c i x) (a.val.val.2.1 i x)
              (∀ a : Wa, (fun x : E4 => (Pa a).val.1 x) =ᵐ[μ] R a ∧ (Pa a).val.2 = 0) →
              (∀ a : Wa,
                ((fun x : E4 => (E a).val.1 x) =ᵐ[μ]
                  fun x => ∑ i : Fin 4, ∑ j : Fin 4,
                    ((fderiv ℝ (fun y => Dg y i j) x (b i)) • (grad a j).val.1 x +
                      Dg x i j • (grad a j).val.2 i x)) ∧
                ((fun θ : S => (E a).val.2.val.1 θ) =ᵐ[σ]
                  fun θ => -(∑ i : Fin 4, ∑ j : Fin 4,
                    ((θ : E4) i * Dg (θ : E4) i j) • (tr (grad a j)).val.1 θ))) →
              let Ltot : Wa →L[ℝ] Ya := L + Pa + E
              ∀ a : Wa,
                ((fun x : E4 => (Ltot a).val.1 x) =ᵐ[μ]
                  fun x => (∑ i : Fin 4, ∑ j : Fin 4,
                    ((fderiv ℝ (fun y => G y i j) x (b i)) • a.val.val.2.1 j x +
                      G x i j • a.val.val.2.2 j i x)) + R a x) ∧
                ((fun θ : S => (Ltot a).val.2.val.1 θ) =ᵐ[σ]
                  fun θ => -(∑ i : Fin 4, ∑ j : Fin 4,
                    ((θ : E4) i * G (θ : E4) i j) • (tr (grad a j)).val.1 θ)) := by
  dsimp only
  intro Trace W hTrace hComplete hW avg defect _ X tr grad hX hTr hGrad L hLap hGreen
  have hFlat := signed_flat_boundary Trace W hTrace hComplete hW avg defect X tr grad hX hTr hGrad L hLap hGreen
  intro G _ E Pa c hPa hE a
  let La := (L a).val
  let Paa := (Pa a).val
  let Ea := (E a).val
  have hLapRead :
      (fun x : E4 => La.1 x) =ᵐ[μ] fun x => ∑ i : Fin 4, a.val.val.2.2 i i x := by
    change (fun x : E4 => (L a).val.1 x) =ᵐ[μ] _
    rw [hLap a]
    exact Lp.coeFn_finsetSum Finset.univ (fun i : Fin 4 => a.val.val.2.2 i i)
  have hD (i j : Fin 4) (x : E4) :
      fderiv ℝ (fun y : E4 => (G y - (1 : M4)) i j) x (b i) =
        fderiv ℝ (fun y : E4 => G y i j) x (b i) := by
    change fderiv ℝ (fun y : E4 => G y i j - (1 : M4) i j) x (b i) = _
    rw [fderiv_sub_const]
  have hBulkE :
      (fun x : E4 => Ea.1 x) =ᵐ[μ] fun x => ∑ i : Fin 4, ∑ j : Fin 4,
        (fderiv ℝ (fun y : E4 => G y i j) x (b i) • a.val.val.2.1 j x +
          (G x - (1 : M4)) i j • a.val.val.2.2 j i x) := by
    simpa only [hGrad, hD] using (hE a).1
  constructor
  · change (fun x : E4 => ((La.1 + Paa.1) + Ea.1) x) =ᵐ[μ] _
    filter_upwards [Lp.coeFn_add (La.1 + Paa.1) Ea.1, Lp.coeFn_add La.1 Paa.1,
      hLapRead, (hPa a).1, hBulkE] with x hTotal hAdd hL hP hEx
    change ((La.1 + Paa.1) + Ea.1) x = (La.1 + Paa.1) x + Ea.1 x at hTotal
    change (La.1 + Paa.1) x = La.1 x + Paa.1 x at hAdd
    rw [hTotal, hAdd, hL, hP, hEx]
    exact cancel_bulk_identity (G x) (fun i j => fderiv ℝ (fun y : E4 => G y i j) x (b i))
      (fun j => a.val.val.2.1 j x) (fun j i => a.val.val.2.2 j i x) _
  · have hPzero : Paa.2.val.1 = 0 :=
      congrArg (fun t : Trace => t.val.1) (hPa a).2
    have hZeroSlot : (fun θ : S => Paa.2.val.1 θ) =ᵐ[σ] (fun θ : S => (0 : B₀) θ) :=
      Eventually.of_forall fun θ => congrArg (fun f : B₀ => f θ) hPzero
    have hZeroRead : (fun θ : S => Paa.2.val.1 θ) =ᵐ[σ] (fun _ => 0) :=
      hZeroSlot.trans (Lp.coeFn_zero V 3 σ)
    change (fun θ : S => ((La.2.val.1 + Paa.2.val.1) + Ea.2.val.1) θ) =ᵐ[σ] _
    exact (lp_add_three_ae (hFlat a) hZeroRead (hE a).2).trans
      (Eventually.of_forall fun θ => add_signed_boundary_rows (G (θ : E4)) θ
        (fun j => (tr (grad a j)).val.1 θ))

#print axioms the_same_unit_ball_p3_curved_neumann_map_has_its_actual_signed_rows

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3CurvedNeumannMapHasItsActualSignedRows
