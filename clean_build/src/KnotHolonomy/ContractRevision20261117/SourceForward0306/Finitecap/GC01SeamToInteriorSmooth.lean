import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01SeamInverseOnCopy
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualBoundaryInclusion
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualDoubleInteriorReadback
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

/-- Mixed seam to original-interior transition uses the actual native collar
forward map and a fixed copy's signed time. The original boundary inverse,
all overlap domains and the exact resulting native map are matched here. -/
theorem actualSeamToInterior_smooth (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (ε : ℝ) (γ : CapFilledCarrier x d n × ℝ → CapFilledCarrier x d n)
    (H : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 ε) ≃ₜ
      ↥(range (fun z : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 ε) => γ z.val)))
    (hH : ∀ z, (H z).val = γ z.val)
    (hU : IsOpen (range (fun z : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 ε) => γ z.val)))
    (he : ∀ z, collarProductHomeomorph (actualBoundary x d n hn) ε γ H z ∈
      subsetBoundary (actualBoundary x d n hn)
        (range (fun z : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 ε) => γ z.val)) ↔
      z ∈ boundedHalfBoundary (actualBoundary x d n hn) ε)
    (p : actualBoundary x d n hn) (side : Bool) (q : CapFilledCarrier x d n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    let I := modelWithCornersEuclideanHalfSpace 4
    let B := actualBoundary x d n hn
    let U := range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val)
    ContMDiffOn (I.prod (modelWithCornersSelf ℝ ℝ)) I ∞ γ (B ×ˢ Set.Ico 0 ε) →
    let C := collarDoubleEuclideanSeam B U ε hU (collarProductHomeomorph B ε γ H) he p
      (actualBoundaryPartialChart x d n hn p)
    let D := actualDoubleInteriorChart x d n hn side q
    ContDiffOn ℝ ∞ (fun u => D (C.symm u)) (C.target ∩ C.symm ⁻¹' D.source) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  letI := SourceCapFilledSmoothManifold.capFilledIsManifold x d n hn
  letI := actualBoundaryChartedSpace x d n hn
  letI := actualBoundary_smoothAtlas x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  let J := modelWithCornersSelf ℝ ((Fin 3 → ℝ) × ℝ)
  let Jb := modelWithCornersSelf ℝ (Fin 3 → ℝ)
  let K := modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4))
  let R := modelWithCornersSelf ℝ ℝ
  let B := actualBoundary x d n hn
  let U := range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val)
  let bc := actualBoundaryPartialChart x d n hn p
  let C := collarDoubleEuclideanSeam B U ε hU (collarProductHomeomorph B ε γ H) he p bc
  let D := actualDoubleInteriorChart x d n hn side q
  let S := C.target ∩ C.symm ⁻¹' D.source
  let g := fun u : (Fin 3 → ℝ) × ℝ => ((bc.symm u.1).val,signedNormal side u.2)
  dsimp only
  intro hγ
  have hd : ∀ u ∈ S, u.1 ∈ bc.target ∧ signedNormal side u.2 ∈ Set.Ico 0 ε ∧
      C.symm u = inclusion B side (γ (g u)) := by
    intro u hu
    have hw : C.symm u ∈ D.source := hu.2
    rw [actualDoubleInteriorChart_source] at hw
    obtain ⟨b,hb,hbEq⟩ := hw
    exact collarDoubleSeam_inverse_on_copy B ε γ H hH hU he p bc side u hu.1 ⟨b,hbEq⟩
  have hq : ∀ u ∈ S, γ (g u) ∈ (chartAt (EuclideanHalfSpace 4) q).source ∩ Bᶜ := by
    intro u hu
    have hw : inclusion B side (γ (g u)) ∈ D.source := by
      rw [← (hd u hu).2.2]; exact hu.2
    rw [actualDoubleInteriorChart_source] at hw
    obtain ⟨b,hb,hbe⟩ := hw
    have heq : b = γ (g u) := (inclusion_eq_iff B side side b (γ (g u))).mp hbe |>.1
    exact heq ▸ hb
  have hfst : ContMDiffOn J Jb ∞ (fun u : (Fin 3 → ℝ) × ℝ => u.1) S :=
    contDiff_fst.contDiffOn.contMDiffOn
  have hins : ContMDiffOn Jb K ∞ tangentialInsertCLM4 Set.univ :=
    tangentialInsertCLM4.contDiff.contDiffOn.contMDiffOn
  have hzero : ContMDiffOn J K ∞ (fun u => tangentialInsertCLM4 u.1) S :=
    hins.comp hfst (fun _ _ => Set.mem_univ _)
  have hraw : ContMDiffOn J I ∞
      (fun u => (extChartAt I p.val).symm (tangentialInsertCLM4 u.1)) S :=
    (contMDiffOn_extChartAt_symm (I := I) (n := ∞) p.val).comp hzero
      (fun u hu => actualBoundaryPartialChart_target_insert x d n hn p u.1 (hd u hu).1)
  have hbase : ContMDiffOn J I ∞ (fun u => (bc.symm u.1).val) S :=
    hraw.congr (fun u hu => actualBoundaryPartialChart_inverse x d n hn p u.1 (hd u hu).1)
  have htime : ContMDiffOn J R ∞ (fun u : (Fin 3 → ℝ) × ℝ => signedNormal side u.2) S := by
    cases side
    · exact contDiff_snd.contDiffOn.neg.contMDiffOn
    · exact contDiff_snd.contDiffOn.contMDiffOn
  have hg : ContMDiffOn J (I.prod R) ∞ g S := hbase.prodMk htime
  have hflow : ContMDiffOn J I ∞ (fun u => γ (g u)) S := hγ.comp hg
    (fun u hu => ⟨(bc.symm u.1).property,(hd u hu).2.1⟩)
  have hcoord : ContMDiffOn J K ∞ (fun u => extChartAt I q (γ (g u))) S :=
    (contMDiffOn_extChartAt (I := I) (n := ∞) (x := q)).comp hflow
      (fun u hu => (hq u hu).1)
  have hlinear : ContMDiffOn K J ∞ tangentNormalSplit4 Set.univ :=
    tangentNormalSplit4.contDiff.contDiffOn.contMDiffOn
  have hs := (hlinear.comp hcoord (fun _ _ => Set.mem_univ _)).contDiffOn
  apply hs.congr
  intro u hu
  rw [(hd u hu).2.2]
  exact actualDoubleInteriorChart_forward x d n hn side q (γ (g u)) (hq u hu)

#print axioms actualSeamToInterior_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
