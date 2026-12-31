import KnotHolonomy.FullContracts20261013.BoundaryOrbifoldSobolevZero
import Mathlib.Tactic.FinCases
import KnotHolonomy.ProofExecution20261113.HigherCovariantJets
import KnotHolonomy.ProofExecution20261113.TrivialTensorChartSmoothness
import KnotHolonomy.ProofExecution20261113.LocalNativeConnectionRegularity
import KnotHolonomy.ProofExecution20261113.SourceSmoothTensorAdmission
import KnotHolonomy.ProofExecution20261113.LiteralJetReadout
import KnotHolonomy.FullContracts20261013.FloerPerturbations
import Mathlib.Tactic.Abel
import KnotHolonomy.FullContracts20261013.FloerGeometricContracts
import KnotHolonomy.ProofExecution20261113.SourceConnectionFaithfulness

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open Set Function Filter MeasureTheory Bundle Manifold
open scoped Manifold ContDiff ENNReal
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry ManifoldConnections ReferenceConnection
open SingularAnalysis SingularAnalysis.FixedCone SU2HilbertTrace SU2OneForm CompatibleCover
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.FullContracts20261013.BoundaryOrbifoldSobolev

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundarySobolevHasItsActualBanachModel

private theorem cover_read_add (K : Representative) (ν ℓ : ℕ)
    (u v : SmoothExtended K) (x : nativeTubeSourceOpen K) :
    regularCoverCoefficients K ν ℓ (smoothNativeField K (u + v)) x =
      regularCoverCoefficients K ν ℓ (smoothNativeField K u) x +
        regularCoverCoefficients K ν ℓ (smoothNativeField K v) x := by
  unfold regularCoverCoefficients
  rw [← map_add]
  congr 1
  apply PiLp.ext
  intro j
  fin_cases j <;> rfl

private theorem cover_read_smul (K : Representative) (ν ℓ : ℕ)
    (t : ℝ) (u : SmoothExtended K) (x : nativeTubeSourceOpen K) :
    regularCoverCoefficients K ν ℓ (smoothNativeField K (t • u)) x =
      t • regularCoverCoefficients K ν ℓ (smoothNativeField K u) x := by
  unfold regularCoverCoefficients
  rw [← map_smul]
  congr 1
  apply PiLp.ext
  intro j
  fin_cases j <;> rfl

private theorem physical_read_add (K : Representative) (ν : ℝ) (z₀ : Circle)
    (u v : SmoothExtended K) :
    fieldCoordinates K ν z₀ (smoothNativeField K (u + v)) =
      fieldCoordinates K ν z₀ (smoothNativeField K u) +
        fieldCoordinates K ν z₀ (smoothNativeField K v) := by
  funext p
  apply PiLp.ext
  intro j
  fin_cases j <;> rfl

private theorem physical_read_smul (K : Representative) (ν : ℝ) (z₀ : Circle)
    (t : ℝ) (u : SmoothExtended K) :
    fieldCoordinates K ν z₀ (smoothNativeField K (t • u)) =
      t • fieldCoordinates K ν z₀ (smoothNativeField K u) := by
  funext p
  apply PiLp.ext
  intro j
  fin_cases j <;> rfl

private theorem smoothCover_add (K : Representative) (ν ℓ : ℕ)
    (u v : SmoothExtended K) (hu : OrbifoldSmooth K ν ℓ u) (hv : OrbifoldSmooth K ν ℓ v) :
    OrbifoldSmooth K ν ℓ (u + v) := by
  rcases hu with ⟨r, hr, hri, f, hf, hfix⟩
  rcases hv with ⟨s, hs, hsi, g, hg, hgix⟩
  refine ⟨min r s, lt_min hr hs, (min_le_left _ _).trans hri, f + g, ?_, ?_⟩
  · have hleft : {x : Source | ‖x.2‖ < min r s} ⊆ {x : Source | ‖x.2‖ < r} := by
      intro x hx
      change ‖x.2‖ < min r s at hx
      change ‖x.2‖ < r
      exact hx.trans_le (min_le_left r s)
    have hright : {x : Source | ‖x.2‖ < min r s} ⊆ {x : Source | ‖x.2‖ < s} := by
      intro x hx
      change ‖x.2‖ < min r s at hx
      change ‖x.2‖ < s
      exact hx.trans_le (min_le_right r s)
    exact (hf.mono hleft).add (hg.mono hright)
  · intro x hx
    change f (x : Source) + g (x : Source) = _
    rw [hfix x (lt_of_lt_of_le hx (min_le_left _ _)),
      hgix x (lt_of_lt_of_le hx (min_le_right _ _)), cover_read_add]

private theorem smoothCover_smul (K : Representative) (ν ℓ : ℕ)
    (t : ℝ) (u : SmoothExtended K) (hu : OrbifoldSmooth K ν ℓ u) :
    OrbifoldSmooth K ν ℓ (t • u) := by
  rcases hu with ⟨r, hr, hri, f, hf, hfix⟩
  let M : RealForm →L[ℝ] RealForm := t • ContinuousLinearMap.id ℝ RealForm
  have hM : ContMDiff 𝓘(ℝ, RealForm) 𝓘(ℝ, RealForm) ∞ (fun y : RealForm => M y) :=
    M.contDiff.contMDiff
  refine ⟨r, hr, hri, (fun y : RealForm => M y) ∘ f, hM.comp_contMDiffOn hf, ?_⟩
  intro x hx
  change M (f (x : Source)) = _
  have eq_at_x : M (f (x : Source)) = t • f (x : Source) := rfl
  rw [eq_at_x, hfix x hx, cover_read_smul]

private theorem physicalValue_add_confirmed (K : Representative) (ν ℓ : ℕ) (hν : (ν : ℝ) ≠ 0)
    (u v : SmoothExtended K) (hu : OrbifoldSmooth K ν ℓ u) (hv : OrbifoldSmooth K ν ℓ v)
    (hw : OrbifoldSmooth K ν ℓ (u + v)) :
    physicalValue K ν ℓ hν (u + v) hw =
      physicalValue K ν ℓ hν u hu + physicalValue K ν ℓ hν v hv := by
  let U := physicalValue K ν ℓ hν u hu
  let V := physicalValue K ν ℓ hν v hv
  have hU : (U : Complement K → RealForm) =ᵐ[patchedConeMeasure K (ν : ℝ)]
      fieldCoordinates K (ν : ℝ) 1 (smoothNativeField K u) := toH_ae K (ν : ℝ) 1 _ _
  have hV : (V : Complement K → RealForm) =ᵐ[patchedConeMeasure K (ν : ℝ)]
      fieldCoordinates K (ν : ℝ) 1 (smoothNativeField K v) := toH_ae K (ν : ℝ) 1 _ _
  have hW : (physicalValue K ν ℓ hν (u + v) hw : Complement K → RealForm) =ᵐ[patchedConeMeasure K (ν : ℝ)]
      fieldCoordinates K (ν : ℝ) 1 (smoothNativeField K (u + v)) := toH_ae K (ν : ℝ) 1 _ _
  apply Lp.ext
  filter_upwards [hU,hV,hW,Lp.coeFn_add U V] with p hp hq hr hsum
  change _ = (U + V : H K (ν : ℝ)) p
  rw [hr, hsum]
  change fieldCoordinates K (ν : ℝ) 1 (smoothNativeField K (u + v)) p = U p + V p
  rw [hp,hq]
  exact congrFun (physical_read_add K (ν : ℝ) 1 u v) p

private theorem physicalValue_smul_confirmed (K : Representative) (ν ℓ : ℕ) (hν : (ν : ℝ) ≠ 0)
    (t : ℝ) (u : SmoothExtended K) (hu : OrbifoldSmooth K ν ℓ u)
    (hw : OrbifoldSmooth K ν ℓ (t • u)) :
    physicalValue K ν ℓ hν (t • u) hw = t • physicalValue K ν ℓ hν u hu := by
  let U := physicalValue K ν ℓ hν u hu
  have hU : (U : Complement K → RealForm) =ᵐ[patchedConeMeasure K (ν : ℝ)]
      fieldCoordinates K (ν : ℝ) 1 (smoothNativeField K u) := toH_ae K (ν : ℝ) 1 _ _
  have hW : (physicalValue K ν ℓ hν (t • u) hw : Complement K → RealForm) =ᵐ[patchedConeMeasure K (ν : ℝ)]
      fieldCoordinates K (ν : ℝ) 1 (smoothNativeField K (t • u)) := toH_ae K (ν : ℝ) 1 _ _
  apply Lp.ext
  filter_upwards [hU,hW,Lp.coeFn_smul t U] with p hp hq hscale
  change _ = (t • U : H K (ν : ℝ)) p
  rw [hq,hscale]
  change fieldCoordinates K (ν : ℝ) 1 (smoothNativeField K (t • u)) p = t • U p
  rw [hp]
  exact congrFun (physical_read_smul K (ν : ℝ) 1 t u) p

/-- On the actual native covered smooth fields, the same chosen killing gauge and
patched cone chart support both sum and real scalar multiplication, and the true
physical zero-order class reads those same operations. -/
theorem actual_original_cover_and_physical_L2_preserve_sum_and_scale
    (K : Representative) (ν ℓ : ℕ) (hν : (ν : ℝ) ≠ 0)
    (u v : SmoothExtended K) (hu : OrbifoldSmooth K ν ℓ u) (hv : OrbifoldSmooth K ν ℓ v)
    (t : ℝ) :
    (∃ hs : OrbifoldSmooth K ν ℓ (u + v),
      physicalValue K ν ℓ hν (u + v) hs =
        physicalValue K ν ℓ hν u hu + physicalValue K ν ℓ hν v hv) ∧
    (∃ hc : OrbifoldSmooth K ν ℓ (t • u),
      physicalValue K ν ℓ hν (t • u) hc =
        t • physicalValue K ν ℓ hν u hu) :=
  ⟨⟨smoothCover_add K ν ℓ u v hu hv,physicalValue_add_confirmed K ν ℓ hν u v hu hv _⟩,
    ⟨smoothCover_smul K ν ℓ t u hu,physicalValue_smul_confirmed K ν ℓ hν t u hu _⟩⟩

example :
    ∀ (K : Representative) (n ell : ℕ) (hn : (n : ℝ) ≠ 0)
      (f g : SmoothExtended K) (hf : OrbifoldSmooth K n ell f) (hg : OrbifoldSmooth K n ell g)
      (c : ℝ),
      (∃ h : OrbifoldSmooth K n ell (f+g),
        physicalValue K n ell hn (f+g) h = physicalValue K n ell hn f hf + physicalValue K n ell hn g hg) ∧
      (∃ h : OrbifoldSmooth K n ell (c • f),
        physicalValue K n ell hn (c • f) h = c • physicalValue K n ell hn f hf) :=
  actual_original_cover_and_physical_L2_preserve_sum_and_scale

#print axioms actual_original_cover_and_physical_L2_preserve_sum_and_scale

end KnotHolonomy.ProofExecution20261113.OriginalBoundarySobolevHasItsActualBanachModel


open scoped Topology BigOperators
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ProofExecution20261113.FirstCovariantTensor
open KnotHolonomy.ProofExecution20261113.TrivialTensorChartSmoothness
open KnotHolonomy.ProofExecution20261113.HigherCovariantJets
open KnotHolonomy.ProofExecution20261113.LiteralJetReadout
open KnotHolonomy.ProofExecution20261113.CFCMetricReadout
open KnotHolonomy.ProofExecution20261113.SourceSmoothTensorAdmission
open KnotHolonomy.ProofExecution20261113.LocalNativeConnectionRegularity
open KnotHolonomy.FullContracts20261013.FloerPerturbations

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundarySobolevHasItsActualBanachModel

private abbrev T₃ (K : Representative) (p : ℕ) :=
  Tensor (n := 3) (V := Bundle.Trivial (Complement K) HilbertSU2) p

private theorem smooth₃_add (K : Representative) {p : ℕ} (T S : T₃ K p)
    (hT : SmoothTensor HilbertSU2 T) (hS : SmoothTensor HilbertSU2 S) :
    SmoothTensor HilbertSU2 (T + S) := by
  apply (original_smooth_iff_chart HilbertSU2 _).2
  intro q i
  simpa only [Pi.add_apply,ContinuousMultilinearMap.add_apply] using
    (((original_smooth_iff_chart HilbertSU2 T).1 hT q i).add
      ((original_smooth_iff_chart HilbertSU2 S).1 hS q i))

private theorem smooth₃_smul (K : Representative) {p : ℕ} (T : T₃ K p)
    (hT : SmoothTensor HilbertSU2 T) (c : ℝ) :
    SmoothTensor HilbertSU2 (c • T) := by
  apply (original_smooth_iff_chart HilbertSU2 _).2
  intro q i
  simpa only [Pi.smul_apply,ContinuousMultilinearMap.smul_apply] using
    (((original_smooth_iff_chart HilbertSU2 T).1 hT q i).const_smul c)

section OnTheOriginalThreeDimensionalComplement
variable (K : Representative) (g : SmoothMetric (n := 3) (Complement K))
  (D : CovariantDerivative (𝓡 3) HilbertSU2 (Bundle.Trivial (Complement K) HilbertSU2))
  {p : ℕ}

private theorem first₃_add (T S : T₃ K p)
    (hT : SmoothTensor HilbertSU2 T) (hS : SmoothTensor HilbertSU2 S) :
    (fun q => firstTensor HilbertSU2 g D (T + S) (smooth₃_add K T S hT hS) q) =
      (fun q => firstTensor HilbertSU2 g D T hT q + firstTensor HilbertSU2 g D S hS q) := by
  funext q
  apply ContinuousMultilinearMap.ext
  intro v
  simp only [ContinuousMultilinearMap.add_apply]
  rw [congrFun (firstTensor_full_value HilbertSU2 g D (T+S) (smooth₃_add K T S hT hS) q) v,
    congrFun (firstTensor_full_value HilbertSU2 g D T hT q) v,
    congrFun (firstTensor_full_value HilbertSU2 g D S hS q) v]
  let Y : Fin p → VectorField (n := 3) (M := Complement K) :=
    fun i => FiberBundle.extend (Model 3) (v i.succ)
  have hY : ∀ i, MDifferentiableAt (𝓡 3) (𝓡 3).tangent
      (fun x => (⟨x, Y i x⟩ : TangentBundle (𝓡 3) (Complement K))) q := by
    intro i
    exact FiberBundle.mdifferentiableAt_extend (𝓡 3) (Model 3) (v i.succ)
  have hTe := tensorEvaluation_mdifferentiableAt HilbertSU2 T hT q Y hY
  have hSe := tensorEvaluation_mdifferentiableAt HilbertSU2 S hS q Y hY
  have hcov := D.isCovariantDerivativeOnUniv.add hTe hSe
  simp only [jetAt, iteratedCovariantJet, covariantStep, Pi.add_apply,
    ContinuousMultilinearMap.add_apply] at *
  change D ((fun x => T x (fun i => Y i x)) + (fun x => S x (fun i => Y i x))) q _ - _ = _
  rw [hcov]
  simp only [ContinuousLinearMap.add_apply, Finset.sum_add_distrib]
  abel

private theorem first₃_smul (T : T₃ K p) (hT : SmoothTensor HilbertSU2 T) (c : ℝ) :
    (fun q => firstTensor HilbertSU2 g D (c • T) (smooth₃_smul K T hT c) q) =
      c • (fun q => firstTensor HilbertSU2 g D T hT q) := by
  funext q
  apply ContinuousMultilinearMap.ext
  intro v
  simp only [Pi.smul_apply,ContinuousMultilinearMap.smul_apply]
  rw [congrFun (firstTensor_full_value HilbertSU2 g D (c • T) (smooth₃_smul K T hT c) q) v,
    congrFun (firstTensor_full_value HilbertSU2 g D T hT q) v]
  let Y : Fin p → VectorField (n := 3) (M := Complement K) :=
    fun i => FiberBundle.extend (Model 3) (v i.succ)
  have hY : ∀ i, MDifferentiableAt (𝓡 3) (𝓡 3).tangent
      (fun x => (⟨x, Y i x⟩ : TangentBundle (𝓡 3) (Complement K))) q := by
    intro i
    exact FiberBundle.mdifferentiableAt_extend (𝓡 3) (Model 3) (v i.succ)
  have hTe := tensorEvaluation_mdifferentiableAt HilbertSU2 T hT q Y hY
  have hcov := D.isCovariantDerivativeOnUniv.smul_const c hTe
  simp only [jetAt, iteratedCovariantJet, covariantStep,Pi.smul_apply,ContinuousMultilinearMap.smul_apply] at *
  change D (c • (fun x => T x (fun i => Y i x))) q _ - _ = _
  rw [hcov]
  simp only [ContinuousLinearMap.smul_apply,Finset.smul_sum,smul_sub] <;> rfl

variable (hD : ∀ (U : Set (Complement K)), IsOpen U →
  ContMDiffCovariantDerivativeOn (F := HilbertSU2) ∞ D.toFun U)

private theorem smooth_jet₃_add (T S : T₃ K p)
    (hT : SmoothTensor HilbertSU2 T) (hS : SmoothTensor HilbertSU2 S) (j : ℕ) :
    smoothJetTensor HilbertSU2 g D (T+S) (smooth₃_add K T S hT hS) hD j =
      smoothJetTensor HilbertSU2 g D T hT hD j + smoothJetTensor HilbertSU2 g D S hS hD j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [smoothJetTensor_succ,smoothJetTensor_succ,smoothJetTensor_succ]
    let a := smoothJetTensor HilbertSU2 g D T hT hD j
    let b := smoothJetTensor HilbertSU2 g D S hS hD j
    have ha := smoothJetTensor_smooth HilbertSU2 g D T hT hD j
    have hb := smoothJetTensor_smooth HilbertSU2 g D S hS hD j
    have he :
      (⟨smoothJetTensor HilbertSU2 g D (T+S) (smooth₃_add K T S hT hS) hD j,
        smoothJetTensor_smooth HilbertSU2 g D (T+S) (smooth₃_add K T S hT hS) hD j⟩ :
           {W : T₃ K (tensorRank p j) // SmoothTensor HilbertSU2 W}) =
      ⟨a + b,smooth₃_add K a b ha hb⟩ := Subtype.ext ih
    exact (congrArg (fun (x : {W : T₃ K (tensorRank p j) // SmoothTensor HilbertSU2 W}) =>
      fun q => firstTensor HilbertSU2 g D x.val x.property q) he).trans
      (first₃_add K g D a b ha hb)

private theorem smooth_jet₃_smul (T : T₃ K p)
    (hT : SmoothTensor HilbertSU2 T) (c : ℝ) (j : ℕ) :
    smoothJetTensor HilbertSU2 g D (c • T) (smooth₃_smul K T hT c) hD j =
      c • smoothJetTensor HilbertSU2 g D T hT hD j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [smoothJetTensor_succ,smoothJetTensor_succ]
    let a := smoothJetTensor HilbertSU2 g D T hT hD j
    have ha := smoothJetTensor_smooth HilbertSU2 g D T hT hD j
    have he :
      (⟨smoothJetTensor HilbertSU2 g D (c • T) (smooth₃_smul K T hT c) hD j,
        smoothJetTensor_smooth HilbertSU2 g D (c • T) (smooth₃_smul K T hT c) hD j⟩ :
          {W : T₃ K (tensorRank p j) // SmoothTensor HilbertSU2 W}) =
      ⟨c • a,smooth₃_smul K a ha c⟩ := Subtype.ext ih
    exact (congrArg (fun (x : {W : T₃ K (tensorRank p j) // SmoothTensor HilbertSU2 W}) =>
      fun q => firstTensor HilbertSU2 g D x.val x.property q) he).trans
      (first₃_smul K g D a ha c)

include hD

private theorem weighted_jet₃_add (T S : T₃ K p)
    (hT : SmoothTensor HilbertSU2 T) (hS : SmoothTensor HilbertSU2 S) (j : ℕ) :
    weightedJet HilbertSU2 g D coefficientBasis (fun _ => 1) (T+S) j =
      weightedJet HilbertSU2 g D coefficientBasis (fun _ => 1) T j +
        weightedJet HilbertSU2 g D coefficientBasis (fun _ => 1) S j := by
  funext q
  have hR (a : T₃ K p) (ha : SmoothTensor HilbertSU2 a) :=
    weightedJet_eq_smul_originalTensorReadout HilbertSU2 g D coefficientBasis (fun _ => 1) a j q _
      (smoothJetTensor_full_value HilbertSU2 g D a ha hD j q).symm
  simp only [Pi.add_apply]
  rw [hR (T+S) (smooth₃_add K T S hT hS),hR T hT,hR S hS]
  simp only [one_smul]
  have he := congrFun (smooth_jet₃_add K g D hD T S hT hS j) q
  rw [he]
  exact map_add _ _ _

private theorem weighted_jet₃_smul (T : T₃ K p) (hT : SmoothTensor HilbertSU2 T)
    (c : ℝ) (j : ℕ) :
    weightedJet HilbertSU2 g D coefficientBasis (fun _ => 1) (c • T) j =
      c • weightedJet HilbertSU2 g D coefficientBasis (fun _ => 1) T j := by
  funext q
  have hR (a : T₃ K p) (ha : SmoothTensor HilbertSU2 a) :=
    weightedJet_eq_smul_originalTensorReadout HilbertSU2 g D coefficientBasis (fun _ => 1) a j q _
      (smoothJetTensor_full_value HilbertSU2 g D a ha hD j q).symm
  simp only [Pi.smul_apply]
  rw [hR (c • T) (smooth₃_smul K T hT c),hR T hT]
  simp only [one_smul]
  have he := congrFun (smooth_jet₃_smul K g D hD T hT c j) q
  rw [he]
  exact (originalTensorReadout (V := Bundle.Trivial (Complement K) HilbertSU2)
    (p := tensorRank p j) HilbertSU2 g q coefficientBasis).map_smul c
      (smoothJetTensor HilbertSU2 g D T hT hD j q)

end OnTheOriginalThreeDimensionalComplement

/-- Linearity on actual smooth native one-forms uses the same base connection
whose local C∞ condition is supplied by the original SmoothConnection. -/
theorem actual_original_all_weighted_jet_rows_preserve_sum_and_scale
    (K : Representative) (ν : ℕ) (hν : (ν : ℝ) ≠ 0) (a₀ : SmoothConnection K)
    (a b : ConeSmoothOneForm K HilbertSU2) (t : ℝ) (j : ℕ) :
    oneJet K ν hν a₀.val a₀.property.1 (a+b) j =
      oneJet K ν hν a₀.val a₀.property.1 a j + oneJet K ν hν a₀.val a₀.property.1 b j ∧
    oneJet K ν hν a₀.val a₀.property.1 (t • a) j =
      t • oneJet K ν hν a₀.val a₀.property.1 a j := by
  let D := normConnection K a₀.val a₀.property.1
  let g := KnotHolonomy.FullContracts20261013.BoundaryConeMetric.metric K (ν : ℝ) hν
  have hD (U : Set (Complement K)) (hU : IsOpen U) :
      ContMDiffCovariantDerivativeOn (F := HilbertSU2) ∞ D.toFun U :=
    hilbertNativeAdjointConnection_contMDiffOn a₀.val a₀.property.1 a₀.property.2 U hU
  have ha := oneTensor_smooth K (oneAsExtended K a)
  have hb := oneTensor_smooth K (oneAsExtended K b)
  have hx : oneTensor K (a+b) = oneTensor K a + oneTensor K b := by
    funext q
    apply ContinuousMultilinearMap.ext
    intro v
    rfl
  have hy : oneTensor K (t • a) = t • oneTensor K a := by
    funext q
    apply ContinuousMultilinearMap.ext
    intro v
    rfl
  constructor
  · unfold oneJet
    rw [hx]
    exact weighted_jet₃_add K g D hD (oneTensor K a) (oneTensor K b) ha hb j
  · unfold oneJet
    rw [hy]
    exact weighted_jet₃_smul K g D hD (oneTensor K a) ha t j

example :
    ∀ (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0) (R : SmoothConnection K)
       (u v : ConeSmoothOneForm K HilbertSU2) (c : ℝ) (m : ℕ),
         oneJet K n hn R.val R.property.1 (u + v) m =
           oneJet K n hn R.val R.property.1 u m + oneJet K n hn R.val R.property.1 v m ∧
         oneJet K n hn R.val R.property.1 (c • u) m =
           c • oneJet K n hn R.val R.property.1 u m :=
    actual_original_all_weighted_jet_rows_preserve_sum_and_scale

#print axioms actual_original_all_weighted_jet_rows_preserve_sum_and_scale

end KnotHolonomy.ProofExecution20261113.OriginalBoundarySobolevHasItsActualBanachModel


open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.FloerGeometricContracts
open KnotHolonomy.ProofExecution20261113.SourceConnectionFaithfulness
open scoped Topology

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundarySobolevHasItsActualBanachModel

private theorem one_as_extended_add (K : Representative) (a b : ConeSmoothOneForm K HilbertSU2) :
    oneAsExtended K (a+b) = oneAsExtended K a + oneAsExtended K b := by
  apply Prod.ext
  · simp [oneAsExtended]
  · rfl

private theorem one_as_extended_smul (K : Representative) (t : ℝ) (a : ConeSmoothOneForm K HilbertSU2) :
    oneAsExtended K (t • a) = t • oneAsExtended K a := by
  apply Prod.ext
  · simp [oneAsExtended]
    apply ContMDiffSection.ext
    intro x
    change (0 : HilbertSU2) = t • (0 : HilbertSU2)
    symm
    exact smul_zero t
  · rfl

section ExactNativeCore
variable (K : Representative) (n ell : ℕ) (hn : (n : ℝ) ≠ 0) (A : SmoothConnection K) (k : ℕ)

private theorem actual_core_sum (a b : Core K n ell hn A k) :
    ∃ c : Core K n ell hn A k, c.val = a.val + b.val ∧
      oneFormJetLpMap K n ell hn A.val A.property.1 k c =
        oneFormJetLpMap K n ell hn A.val A.property.1 k a + oneFormJetLpMap K n ell hn A.val A.property.1 k b := by
  obtain ⟨hs,hr⟩ := (actual_original_cover_and_physical_L2_preserve_sum_and_scale K n ell hn
    (oneAsExtended K a.val) (oneAsExtended K b.val) a.property.1 b.property.1 0).1
  have hs' : OrbifoldSmooth K n ell (oneAsExtended K (a.val+b.val)) := by
    simpa only [one_as_extended_add] using hs
  have hJ (j : Fin k) :
      oneJet K n hn A.val A.property.1 (a.val+b.val) (j.val+1) =
        oneJet K n hn A.val A.property.1 a.val (j.val+1) +
          oneJet K n hn A.val A.property.1 b.val (j.val+1) :=
    (actual_original_all_weighted_jet_rows_preserve_sum_and_scale K n hn A a.val b.val 0 (j.val+1)).1
  have hM (j : Fin k) : MemLp (oneJet K n hn A.val A.property.1 (a.val+b.val) (j.val+1)) 2
      (patchedConeMeasure K (n : ℝ)) := by
    rw [hJ j]
    exact (a.property.2 j).add (b.property.2 j)
  let c : Core K n ell hn A k := ⟨a.val+b.val, hs',hM⟩
  refine ⟨c,rfl,?_⟩
  have h0 : physicalValue K n ell hn (oneAsExtended K (a.val+b.val)) hs' =
      physicalValue K n ell hn (oneAsExtended K a.val) a.property.1 +
        physicalValue K n ell hn (oneAsExtended K b.val) b.property.1 := by
    have lift (u : SmoothExtended K)
        (e : u = oneAsExtended K a.val + oneAsExtended K b.val) (hu : OrbifoldSmooth K n ell u) :
        physicalValue K n ell hn u hu =
          physicalValue K n ell hn (oneAsExtended K a.val) a.property.1 +
            physicalValue K n ell hn (oneAsExtended K b.val) b.property.1 := by
      subst u
      exact hr
    exact lift _ (one_as_extended_add K a.val b.val) hs'
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · exact h0
  · apply PiLp.ext
    intro j
    have ha := a.property.2 j
    have hb := b.property.2 j
    change (hM j).toLp (oneJet K n hn A.val A.property.1 (a.val+b.val) (j.val+1)) =
      ha.toLp _ + hb.toLp _
    rw [← MemLp.toLp_add ha hb]
    exact (MemLp.toLp_eq_toLp_iff _ _).2 (Filter.Eventually.of_forall
      (congrFun (hJ j)))

private theorem actual_core_scale (t : ℝ) (a : Core K n ell hn A k) :
    ∃ b : Core K n ell hn A k, b.val = t • a.val ∧
      oneFormJetLpMap K n ell hn A.val A.property.1 k b =
        t • oneFormJetLpMap K n ell hn A.val A.property.1 k a := by
  obtain ⟨hs,hr⟩ := (actual_original_cover_and_physical_L2_preserve_sum_and_scale K n ell hn
    (oneAsExtended K a.val) (oneAsExtended K a.val) a.property.1 a.property.1 t).2
  have hs' : OrbifoldSmooth K n ell (oneAsExtended K (t • a.val)) := by
    simpa only [one_as_extended_smul] using hs
  have hJ (j : Fin k) :
      oneJet K n hn A.val A.property.1 (t • a.val) (j.val+1) =
        t • oneJet K n hn A.val A.property.1 a.val (j.val+1) :=
    (actual_original_all_weighted_jet_rows_preserve_sum_and_scale K n hn A a.val a.val t (j.val+1)).2
  have hM (j : Fin k) : MemLp (oneJet K n hn A.val A.property.1 (t • a.val) (j.val+1)) 2
      (patchedConeMeasure K (n : ℝ)) := by
    rw [hJ j]
    exact (a.property.2 j).const_smul t
  let b : Core K n ell hn A k := ⟨t • a.val, hs',hM⟩
  refine ⟨b,rfl,?_⟩
  have h0 : physicalValue K n ell hn (oneAsExtended K (t • a.val)) hs' =
        t • physicalValue K n ell hn (oneAsExtended K a.val) a.property.1 := by
    have lift (u : SmoothExtended K)
        (e : u = t • oneAsExtended K a.val) (hu : OrbifoldSmooth K n ell u) :
        physicalValue K n ell hn u hu = t • physicalValue K n ell hn (oneAsExtended K a.val) a.property.1 := by
      subst u
      exact hr
    exact lift _ (one_as_extended_smul K t a.val) hs'
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · exact h0
  · apply PiLp.ext
    intro j
    have ha := a.property.2 j
    change (hM j).toLp (oneJet K n hn A.val A.property.1 (t • a.val) (j.val+1)) =
      t • ha.toLp _
    rw [← MemLp.toLp_const_smul t ha]
    exact (MemLp.toLp_eq_toLp_iff _ _).2 (Filter.Eventually.of_forall
      (congrFun (hJ j)))

private def actualCoreJetRange : Submodule ℝ (OneJetL2 K n k) where
  carrier := Set.range (oneFormJetLpMap K n ell hn A.val A.property.1 k)
  zero_mem' := ⟨zeroOneFormCore K n ell hn A.val A.property.1 k,
    oneFormJetLpMap_zero K n ell hn A.val A.property.1 k⟩
  add_mem' := by
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    obtain ⟨c,_,hc⟩ := actual_core_sum K n ell hn A k a b
    exact ⟨c,hc⟩
  smul_mem' := by
    rintro t _ ⟨a,rfl⟩
    obtain ⟨b,_,hb⟩ := actual_core_scale K n ell hn A k t a
    exact ⟨b,hb⟩

private theorem actual_original_jet_range_closes_to_its_exact_span :
    closure (Set.range (oneFormJetLpMap K n ell hn A.val A.property.1 k)) =
        (jetSubmodule K n ell hn A k : Set (OneJetL2 K n k)) := by
  let M := actualCoreJetRange K n ell hn A k
  have hs : Submodule.span ℝ (Set.range (oneFormJetLpMap K n ell hn A.val A.property.1 k)) = M :=
    le_antisymm (Submodule.span_le.2 fun _ h => h) (fun _ h => Submodule.subset_span h)
  unfold jetSubmodule
  rw [hs,Submodule.topologicalClosure_coe] <;> rfl

private theorem actual_original_full_jet_completion_surjects :
    Function.Surjective (completionToBanach K n ell hn A k) := by
  let E := completionToBanach K n ell hn A k
  have hEclosed : IsClosed (Set.range E) :=
    (completionToBanach_isometry K n ell hn A k).isUniformInducing.isComplete_range.isClosed
  have hincl : Set.range (coreToBanach K n ell hn A k) ⊆ Set.range E := by
    rintro _ ⟨a,rfl⟩
    exact ⟨(a : Configuration K n ell hn A k),completionToBanach_core K n ell hn A k a⟩
  intro y
  have himg :
      ((fun x : BanachConfiguration K n ell hn A k => (x : OneJetL2 K n k)) ''
          Set.range (coreToBanach K n ell hn A k)) =
        Set.range (oneFormJetLpMap K n ell hn A.val A.property.1 k) := by
    ext z
    constructor
    · rintro ⟨_,⟨a,rfl⟩,rfl⟩
      exact ⟨a,rfl⟩
    · rintro ⟨a,rfl⟩
      exact ⟨coreToBanach K n ell hn A k a,⟨a,rfl⟩,rfl⟩
  have hy : y ∈ closure (Set.range (coreToBanach K n ell hn A k)) := by
    apply closure_subtype.mpr
    rw [himg,actual_original_jet_range_closes_to_its_exact_span K n ell hn A k]
    exact y.property
  have hf : y ∈ closure (Set.range E) := closure_mono hincl hy
  rw [hEclosed.closure_eq] at hf
  exact hf

/-- The actual 3D regular-cover completion, not a new model, is the whole closed
linear full-jet submodule, and its physical zero-order realization is faithful. -/
theorem the_original_boundary_sobolev_completion_is_its_actual_banach_model :
    BanachModelComparisonGoal K n ell hn A k := by
  refine ⟨?_,actual_original_jet_range_closes_to_its_exact_span K n ell hn A k,
    actual_original_full_jet_completion_surjects K n ell hn A k,?_⟩
  · refine ⟨⟨zeroOneFormCore K n ell hn A.val A.property.1 k,rfl⟩,?_,?_⟩
    · intro a b
      obtain ⟨c,hc,_⟩ := actual_core_sum K n ell hn A k a b
      exact ⟨c,hc⟩
    · intro t a
      obtain ⟨b,hb,_⟩ := actual_core_scale K n ell hn A k t a
      exact ⟨b,hb⟩
  · exact connectionRealization_injective K n ell hn A.val A.property.1 A.property.2 k

example :
    ∀ (K : Representative) (n ell : ℕ) (hn : (n : ℝ) ≠ 0)
      (A : SmoothConnection K) (k : ℕ),
      BanachModelComparisonGoal K n ell hn A k :=
  the_original_boundary_sobolev_completion_is_its_actual_banach_model

#print axioms the_original_boundary_sobolev_completion_is_its_actual_banach_model

end ExactNativeCore
end KnotHolonomy.ProofExecution20261113.OriginalBoundarySobolevHasItsActualBanachModel
