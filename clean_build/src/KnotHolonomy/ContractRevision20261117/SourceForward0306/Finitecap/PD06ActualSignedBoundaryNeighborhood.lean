import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06ShellClassOnTrueCapCut
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD04 GC01 GC02 DG01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
theorem actualCap_boundaryNeighborhoodSignedCube (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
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
        ∃ (C : Set (ActualAuxiliaryDouble x d n hn)),IsCompact C ∧ C ⊆ range (inclusion B true) ∧
            p.val ∈ interior ((inclusion B true) ⁻¹' C) ∧ shellSet g ⊆ Cᶜ ∧
            let S := integralRelativeChainSequence Cᶜ
            let β := signInteger (SC09.outwardBoundarySign x d n hn p (chartAt Raw3 p p))
            ((S.X₃.d 4 3).hom ((S.g.f 4).hom (β • twoCopyCube g))) = 0 ∧
            0 < (fderiv ℝ (trueSeamClock (chartAt Raw3 p p) r ε) 0).det * actualDoubleGeneratorCalibration x d n hn (.inr p) (chartAt Raw3 p p,ε/4) * (β : ℝ) := by
  let B := actualBoundary x d n hn
  letI := actualBoundaryChartedSpace x d n hn
  dsimp only
  letI := SourceCapFilledCompact.capFilled_compactSpace x d n hn
  let W := actualGC01Data x d n hn
  have cert := W.certificate
  unfold ActualDoubleCertificate at cert
  dsimp only at cert
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hT,_⟩ := cert
  letI : T2Space (ActualAuxiliaryDouble x d n hn) := hT
  letI := SourceCapFilledHausdorff.capFilled_t2Space x d n
  obtain ⟨ε,he,γ,Gen,laws,cover⟩ := actualCap_signedSeamShell x d n hn
  refine ⟨ε,he,γ,Gen,laws,?_⟩;intro p
  obtain ⟨r,hr,f,G,f0,fc,gv,bot,clock,_,sgn⟩ := cover p
  let g := capShellMaps B G
  have miss := physicalShell_avoids_boundaryPoint B p f f0 G bot (Gen (.inr p)) (chartAt Raw3 p p) hr he clock
  obtain ⟨C,cc,sub,ins,avoid⟩ := compact_true_copy_cut B G p miss
  refine ⟨r,hr,f,G,f0,fc,gv,bot,clock,C,cc,sub,ins,avoid,?_,sgn⟩
  simp only [map_zsmul]
  have glue : ∀ y,y 3 = -1 → g true y = g false y := fun y hy =>
    (inclusion_eq_iff B true false _ _).mpr ⟨rfl,Or.inr ((bot y hy) ▸ (f _).property)⟩
  exact (congrArg (fun v => (signInteger (SC09.outwardBoundarySign x d n hn p (chartAt Raw3 p p))) • v) (twoCopy_closed_on_cut g glue C avoid)).trans (zsmul_zero _)
#print axioms actualCap_boundaryNeighborhoodSignedCube
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
