import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06PhysicalBottomChainReadback
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD04 GC01 GC02 DG01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
theorem actualCap_trueSeamCube (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    let B := actualBoundary x d n hn
    letI := actualBoundaryChartedSpace x d n hn
    ∃ ε : ℝ, 0 < ε ∧ ∃ γ : CapFilledCarrier x d n × ℝ → CapFilledCarrier x d n,
      ∃ Gen : ActualDoubleGenerator x d n hn → OpenPartialHomeomorph (ActualAuxiliaryDouble x d n hn) DoubleCoordinates,
      ProducedGeneratorOrientationLaws x d n hn Gen (actualGC01Data x d n hn).atlas ∧
      ∀ p : B, ∃ (r : ℝ),0 < r ∧ ∃ (f : C(V 3,B)) (G : C(V 4,CapFilledCarrier x d n)),
        f 0 = p ∧ (∀ y,chartAt Raw3 p (f y) = chartAt Raw3 p p + r • tanCube y) ∧
        (∀ y,G y = γ ((f (tangentialProjection y)).val,inwardTime ε y)) ∧
        (∀ y,G y ∈ B ↔ inwardTime ε y = 0) ∧
        (∀ y,y 3 = -1 → G y = (f (tangentialProjection y)).val) ∧
        (∀ y,inclusion B true (G y) ∈ (Gen (.inr p)).source ∧ Gen (.inr p) (inclusion B true (G y)) =
          (chartAt Raw3 p p + r • tanCube (tangentialProjection y),inwardTime ε y)) := by
  let B := actualBoundary x d n hn
  letI := actualBoundaryChartedSpace x d n hn
  dsimp only
  let W := actualGC01Data x d n hn
  have cert := W.certificate
  unfold ActualDoubleCertificate at cert
  dsimp only at cert
  obtain ⟨ε,he,γ,H,hH,_,_,hU,hb,_,_,_,_,laws,read,_,_,_,h0,_⟩ := cert
  refine ⟨ε,he,γ,_,laws,?_⟩;intro p
  obtain ⟨r,hr,f,f0,fs,fval⟩ := boundedBoundaryCube (chartAt Raw3 p) p (mem_chart_source _ _)
  let ymap (y : V 4) : ↥(B ×ˢ Ico 0 ε) := ⟨((f (tangentialProjection y)).val,inwardTime ε y), (f _).property,inwardTime_window he y⟩
  have cy : Continuous ymap := by unfold ymap inwardTime unitClamp;fun_prop
  let G : C(V 4,CapFilledCarrier x d n) := ⟨fun y => (H (ymap y)).val,continuous_subtype_val.comp (H.continuous.comp cy)⟩
  have gval (y : V 4) : G y = γ ((f (tangentialProjection y)).val,inwardTime ε y) := hH (ymap y)
  have zero (y : V 4) (hz : inwardTime ε y = 0) : G y = (f (tangentialProjection y)).val := by rw [gval,hz,h0]
  refine ⟨r,hr,f,G,f0,fval,gval,?_,fun y hy => zero y (inwardTime_bottom ε hy),?_⟩
  swap
  · intro y
    have R := read p (f (tangentialProjection y)) true (inwardTime ε y) (inwardTime_window he y)
    rw [gval]
    refine ⟨R.1.mpr (fs _),?_⟩
    exact R.2.trans (Prod.ext (fval _) rfl)
  intro y
  constructor
  · intro hb
    let b : B := ⟨G y,hb⟩
    let p0 : ↥(B ×ˢ Ico 0 ε) := ⟨(b.val,0),b.property,le_rfl,he⟩
    have eq : H (ymap y) = H p0 := Subtype.ext ((hH p0).trans (h0 b)).symm
    exact congrArg (fun v : ↥(B ×ˢ Ico 0 ε) => v.val.2) (H.injective eq)
  · intro hz;rw [zero y hz];exact (f _).property
#print axioms actualCap_trueSeamCube
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
