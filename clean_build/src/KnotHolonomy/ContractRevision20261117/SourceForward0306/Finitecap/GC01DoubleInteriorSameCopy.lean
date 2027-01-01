import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualDoubleInteriorInverse
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel

/-- Same-original-copy interior transitions are the actual original F chart
changes, conjugated by the one fixed full Euclidean linear coordinate split. -/
theorem actualDoubleInteriorChart_same_smooth (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (side : Bool) (p q : CapFilledCarrier x d n) :
    let C := actualDoubleInteriorChart x d n hn side p
    let D := actualDoubleInteriorChart x d n hn side q
    ContDiffOn ℝ ∞ (fun u => D (C.symm u)) (C.target ∩ C.symm ⁻¹' D.source) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  letI := SourceCapFilledSmoothManifold.capFilledIsManifold x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  let J := modelWithCornersSelf ℝ ((Fin 3 → ℝ) × ℝ)
  let K := modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4))
  let B := actualBoundary x d n hn
  let C := actualDoubleInteriorChart x d n hn side p
  let D := actualDoubleInteriorChart x d n hn side q
  let S := C.target ∩ C.symm ⁻¹' D.source
  let f := fun u : (Fin 3 → ℝ) × ℝ => (extChartAt I p).symm (tangentNormalSplit4.symm u)
  have hqsource : ∀ u ∈ S, f u ∈ (chartAt (EuclideanHalfSpace 4) q).source ∩ Bᶜ := by
    intro u hu
    have hInv := actualDoubleInteriorChart_inverse x d n hn side p u hu.1
    have hD : inclusion B side (f u) ∈ D.source := by
      rw [← hInv]
      exact hu.2
    rw [actualDoubleInteriorChart_source] at hD
    obtain ⟨b,hb,he⟩ := hD
    have hbf : b = f u := (inclusion_eq_iff B side side b (f u)).mp he |>.1
    exact hbf ▸ hb
  have hins : ContMDiffOn J K ∞ tangentNormalSplit4.symm S :=
    tangentNormalSplit4.symm.contDiff.contDiffOn.contMDiffOn
  have hnative : ContMDiffOn J I ∞ f S :=
    (contMDiffOn_extChartAt_symm (I := I) (n := ∞) p).comp hins (fun u hu => hu.1.2.1)
  have hcoord : ContMDiffOn J K ∞ (fun u => extChartAt I q (f u)) S :=
    (contMDiffOn_extChartAt (I := I) (n := ∞) (x := q)).comp hnative
      (fun u hu => (hqsource u hu).1)
  have hlinear : ContMDiffOn K J ∞ tangentNormalSplit4 Set.univ :=
    tangentNormalSplit4.contDiff.contDiffOn.contMDiffOn
  have hs : ContDiffOn ℝ ∞ (fun u => tangentNormalSplit4 (extChartAt I q (f u))) S :=
    (hlinear.comp hcoord (fun _ _ => Set.mem_univ _)).contDiffOn
  apply hs.congr
  intro u hu
  have hInv := actualDoubleInteriorChart_inverse x d n hn side p u hu.1
  change D (C.symm u) = _
  rw [hInv]
  exact actualDoubleInteriorChart_forward x d n hn side q (f u) (hqsource u hu)

#print axioms actualDoubleInteriorChart_same_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
