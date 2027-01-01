import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06SignedTwoCopyShellCycle
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06OutwardSignedBoxCalibration
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD04 GC01 GC02 DG01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
def capShellMaps {X : Type} [TopologicalSpace X] (B : Set X) (G : C(V 4,X)) (s : Bool) :
    C(V 4,GC01.Double B) := ⟨fun y => inclusion B s (G y),(inclusion_continuous B s).comp G.continuous⟩
theorem actualCap_signedSeamShell (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    let B := actualBoundary x d n hn
    letI := actualBoundaryChartedSpace x d n hn
    ∃ ε : ℝ, 0 < ε ∧ ∃ γ : CapFilledCarrier x d n × ℝ → CapFilledCarrier x d n,
      ∃ Gen : ActualDoubleGenerator x d n hn → OpenPartialHomeomorph (ActualAuxiliaryDouble x d n hn) DoubleCoordinates,
      ProducedGeneratorOrientationLaws x d n hn Gen (actualGC01Data x d n hn).atlas ∧
      ∀ p : B, ∃ (r : ℝ),0 < r ∧ ∃ (f : C(V 3,B)) (G : C(V 4,CapFilledCarrier x d n)),
        f 0 = p ∧ (∀ y,chartAt Raw3 p (f y) = chartAt Raw3 p p + r • tanCube y) ∧
        (∀ y,G y = γ ((f (tangentialProjection y)).val,inwardTime ε y)) ∧
        (∀ y,y 3 = -1 → G y = (f (tangentialProjection y)).val) ∧
        (∀ y,Gen (.inr p) (inclusion B true (G y)) = (chartAt Raw3 p p + r • tanCube (tangentialProjection y),inwardTime ε y)) ∧
        let g := capShellMaps B G
        ((integralRelativeChainSequence (shellSet g)).g.f 3).hom (((integralSingularChains (ActualAuxiliaryDouble x d n hn)).d 4 3).hom (twoCopyCube g)) = 0 ∧
        0 < (fderiv ℝ (trueSeamClock (chartAt Raw3 p p) r ε) 0).det * actualDoubleGeneratorCalibration x d n hn (.inr p) (chartAt Raw3 p p,ε/4) * (signInteger (SC09.outwardBoundarySign x d n hn p (chartAt Raw3 p p)) : ℝ) := by
  let B := actualBoundary x d n hn
  letI := actualBoundaryChartedSpace x d n hn
  dsimp only
  obtain ⟨ε,he,γ,Gen,laws,cover⟩ := actualCap_trueSeamCube x d n hn
  refine ⟨ε,he,γ,Gen,laws,?_⟩
  intro p
  obtain ⟨r,hr,f,G,f0,fc,gv,_,bot,cert⟩ := cover p
  refine ⟨r,hr,f,G,f0,fc,gv,bot,fun y => (cert y).2,?_,actual_box_calibration x d n hn p _ hr he⟩
  apply twoCopy_boundary_in_shell
  intro y hy
  exact (inclusion_eq_iff B true false _ _).mpr ⟨rfl,Or.inr ((bot y hy) ▸ (f _).property)⟩
#print axioms actualCap_signedSeamShell
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
