import SC24NativeLowerWedge
import SC24ConjugateClosed
import SC28ComplexPairingCupBoundary

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set CategoryTheory CategoryTheory.Limits Manifold MeasureTheory
open scoped Simplicial Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
open SC20Actual SC22 SC22R1 SC22Deck
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold GC01

/-- Degree-zero integration is literal point evaluation with unit mass. -/
theorem coefficientIntegral_zero_degree
    (a : IF01.Coordinates 0 → (IF01.Coordinates 0) [⋀^Fin 0]→L[ℝ] ℂ) :
    coefficientIntegral 0 a = a 0 Fin.elim0 := by
  have he : (fun y => a y (Pi.basisFun ℝ (Fin 0))) = (fun _ => a 0 Fin.elim0) := by
    funext y
    congr 1
    · exact congrArg a (Subsingleton.elim y 0)
    · exact Subsingleton.elim _ _
  unfold coefficientIntegral
  rw [he]
  have hv : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
    exact Measure.pi_empty_univ (fun _ : Fin 0 => (volume : Measure ℝ))
  simp [IF01.coordinateSimplex,IF01.Coordinates,Measure.real,hv]

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

def filledZeroWedge (a b : SC01.OmegaF x d n hn 0) : SC01.OmegaF x d n hn 0 := by
  letI := capFilledChartedSpace x d n hn
  exact SC06.nativeScalarWedge (𝓡∂4) 0 a b

theorem zeroWedge_readback (m : ℕ) (s : (actualSmoothSingular x d n hn) _⦋m⦌)
    (a b : SC01.OmegaF x d n hn 0) :
    ActualAffineReadback x d n hn m 0 s.val (filledZeroWedge x d n hn a b)
      (fun z => SC03.complexWedge₀ 0
        (pullbackCoefficient x d n hn m 0 s a z) (pullbackCoefficient x d n hn m 0 s b z)) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro y U hU f hf hsrc hread z hz hzU
  exact (congrArg₂ (SC03.complexWedge₀ 0)
    (simplexCoefficient_readback x d n hn m 0 s.val s.property a y U hU f hf hsrc hread z hz hzU)
    (simplexCoefficient_readback x d n hn m 0 s.val s.property b y U hU f hf hsrc hread z hz hzU)).trans
    ((SC03.complexWedge₀_comp 0 _ _ _).symm.trans
      (congrArg (fun A => A.compContinuousLinearMap (fderiv ℝ f z))
        (congrFun (SC10.filled_scalar_coordinate (𝓡∂4) 0 a b y) (f z)).symm))

theorem zeroWedge_simplex (a b : SC01.OmegaF x d n hn 0)
    (s : (actualSmoothSingular x d n hn) _⦋0⦌) :
    simplexIntegral x d n hn 0 s.val s.property (filledZeroWedge x d n hn a b) =
      simplexIntegral x d n hn 0 s.val s.property a *
        simplexIntegral x d n hn 0 s.val s.property b := by
  rw [simplexIntegral_readback x d n hn 0 s.val s.property _ _ (zeroWedge_readback x d n hn 0 s a b)]
  unfold simplexIntegral
  rw [coefficientIntegral_zero_degree,coefficientIntegral_zero_degree,coefficientIntegral_zero_degree]
  rfl

theorem front_zero_zero (S : SSet.{0}) (s : S _⦋0⦌) : front S 0 0 s = s := by
  have h : DG01.awFront 0 0 = 𝟙 ⦋0⦌ := by
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext i
    apply Fin.ext
    fin_cases i <;> rfl
  unfold front
  rw [h,op_id,S.map_id]
  rfl

theorem back_zero_zero (S : SSet.{0}) (s : S _⦋0⦌) : back S 0 0 s = s := by
  have h : DG01.awBack 0 0 = 𝟙 ⦋0⦌ := by
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext i
    apply Fin.ext
    fin_cases i <;> rfl
  unfold back
  rw [h,op_id,S.map_id]
  rfl

theorem zero_wedge_cup (a b : SC01.OmegaF x d n hn 0) :
    absoluteIntegration x d n hn 0 (filledZeroWedge x d n hn a b) =
      awCup (actualSmoothSingular x d n hn) 0 0
        (absoluteIntegration x d n hn 0 a) (absoluteIntegration x d n hn 0 b) := by
  apply SC28ComplexPairing.cochain_ext_simplex
  intro s
  have hc := awCup_simplex (actualSmoothSingular x d n hn) 0 0
    (absoluteIntegration x d n hn 0 a) (absoluteIntegration x d n hn 0 b) s
  rw [front_zero_zero,back_zero_zero] at hc
  have hw := absoluteIntegration_generator x d n hn 0 (filledZeroWedge x d n hn a b) s
  have ha := absoluteIntegration_generator x d n hn 0 a s
  have hb := absoluteIntegration_generator x d n hn 0 b s
  exact hw.trans ((zeroWedge_simplex x d n hn a b s).trans
    ((congrArg₂ (fun u v : ℂ => u*v) ha hb).symm.trans hc.symm))

theorem filledZeroWedge_trace_zero (a : SC01.Erel x d n hn 0)
    (b : SC01.OmegaF x d n hn 0) :
    SC01.tangentialTrace x d n hn 0 (filledZeroWedge x d n hn a.val b) = 0 := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := actualBoundaryChartedSpace x d n hn
  letI := actualBoundary_smoothAtlas x d n hn
  have hnat : SC01.tangentialTrace x d n hn 0 (filledZeroWedge x d n hn a.val b) =
      SC06.nativeScalarWedge (𝓘(ℝ,Fin 3 → ℝ)) 0
        (SC01.tangentialTrace x d n hn 0 a.val) (SC01.tangentialTrace x d n hn 0 b) := by
    apply Subtype.ext
    funext y
    exact SC03.complexWedge₀_comp (E := KnotHolonomy.Dots.SharedGeometry.E4) (F := Fin 3 → ℝ) 0 _ _ _
  have ha : SC01.tangentialTrace x d n hn 0 a.val = 0 := a.property
  rw [hnat,ha]
  apply Subtype.ext
  funext y
  ext v
  change (0 : ℂ) * _ = 0
  simp

def relativeZeroWedge (a : SC01.Erel x d n hn 0) (b : SC01.OmegaF x d n hn 0) :
    SC01.Erel x d n hn 0 := ⟨filledZeroWedge x d n hn a.val b,filledZeroWedge_trace_zero x d n hn a b⟩

theorem relative_zero_wedge_cup (a : SC01.Erel x d n hn 0) (b : SC01.OmegaF x d n hn 0) :
    relativeIntegration x d n hn 0 (relativeZeroWedge x d n hn a b) =
      relativeAWCup (filledSmoothBoundaryPair x d n hn) 0 0
        (relativeIntegration x d n hn 0 a) (absoluteIntegration x d n hn 0 b) := by
  apply (cancel_epi ((filledSmoothBoundaryPair x d n hn).chainComplexπ rationalCoeff |>.f 0)).mp
  change relativeForget _ 0 _ = relativeForget _ 0 _
  have hL := relativeIntegration_forget x d n hn 0 (relativeZeroWedge x d n hn a b)
  have hR := relativeAWCup_forget (filledSmoothBoundaryPair x d n hn) 0 0
    (relativeIntegration x d n hn 0 a) (absoluteIntegration x d n hn 0 b)
  have hF := congrArg (fun A => awCup (actualSmoothSingular x d n hn) 0 0 A
    (absoluteIntegration x d n hn 0 b)) (relativeIntegration_forget x d n hn 0 a)
  exact hL.trans ((zero_wedge_cup x d n hn a.val b).trans (hR.trans hF).symm)

theorem first_zero_wedge_cup (a : SC01.Erel x d n hn 0) (b : SC01.OmegaF x d n hn 0) :
    relativeIntegration x d n hn 0
      (relativeZeroWedge x d n hn (conjugateRelative x d n hn 0 a) b) =
      firstIntegrationCup x d n hn 0 0 a b := by
  rw [firstIntegrationCup_conjugation]
  exact relative_zero_wedge_cup x d n hn (conjugateRelative x d n hn 0 a) b

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
