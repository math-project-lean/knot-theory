import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01SeamNativeInverseDictionary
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

/-- Mixed original-interior to seam transition. The input smoothness law is
precisely the SAME actual collar inverse already produced by the original-F
collar theorem; the transition identity and all domain matching are proved. -/
theorem actualInteriorToSeam_smooth (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (ε : ℝ) (γ : CapFilledCarrier x d n × ℝ → CapFilledCarrier x d n)
    (H : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 ε) ≃ₜ
      ↥(range (fun z : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 ε) => γ z.val)))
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
    ContMDiffOn I (I.prod (modelWithCornersSelf ℝ ℝ)) ∞ (collarInverseMap B ε γ H) U →
    let C := actualDoubleInteriorChart x d n hn side q
    let D := collarDoubleEuclideanSeam B U ε hU (collarProductHomeomorph B ε γ H) he p
      (actualBoundaryPartialChart x d n hn p)
    ContDiffOn ℝ ∞ (fun u => D (C.symm u)) (C.target ∩ C.symm ⁻¹' D.source) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  letI := SourceCapFilledSmoothManifold.capFilledIsManifold x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  let J := modelWithCornersSelf ℝ ((Fin 3 → ℝ) × ℝ)
  let K := modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4))
  let R := modelWithCornersSelf ℝ ℝ
  let B := actualBoundary x d n hn
  let U := range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val)
  let β := collarInverseMap B ε γ H
  let C := actualDoubleInteriorChart x d n hn side q
  let D := collarDoubleEuclideanSeam B U ε hU (collarProductHomeomorph B ε γ H) he p
    (actualBoundaryPartialChart x d n hn p)
  let S := C.target ∩ C.symm ⁻¹' D.source
  let f := fun u : (Fin 3 → ℝ) × ℝ => (extChartAt I q).symm (tangentNormalSplit4.symm u)
  dsimp only
  intro hβ
  have hcopy : ∀ u ∈ S, C.symm u = inclusion B side (f u) :=
    fun u hu => actualDoubleInteriorChart_inverse x d n hn side q u hu.1
  have hregion : MapsTo f S U := by
    intro u hu
    have hr := collarDoubleEuclideanSeam_projection_region B U ε hU
      (collarProductHomeomorph B ε γ H) he p (actualBoundaryPartialChart x d n hn p)
      (C.symm u) hu.2
    rw [hcopy u hu,projection_inclusion] at hr
    exact hr
  have hdict : ∀ u ∈ S,
      (β (f u)).1 ∈ (chartAt (EuclideanHalfSpace 4) p.val).source ∧
      D (C.symm u) = (tangentialProjectCLM4 (extChartAt I p.val (β (f u)).1),
        signedNormal side (β (f u)).2) := by
    intro u hu
    have hw : inclusion B side (f u) ∈ D.source := by
      rw [← hcopy u hu]; exact hu.2
    have h := actualSeam_nativeInverse_dictionary x d n hn ε γ H hU he p side
      ⟨f u,hregion hu⟩ hw
    exact ⟨h.1,(congrArg D (hcopy u hu)).trans h.2⟩
  have hins : ContMDiffOn J K ∞ tangentNormalSplit4.symm S :=
    tangentNormalSplit4.symm.contDiff.contDiffOn.contMDiffOn
  have hf : ContMDiffOn J I ∞ f S :=
    (contMDiffOn_extChartAt_symm (I := I) (n := ∞) q).comp hins (fun u hu => hu.1.2.1)
  have hb : ContMDiffOn J (I.prod R) ∞ (fun u => β (f u)) S := hβ.comp hf hregion
  have hfst : ContMDiffOn (I.prod R) I ∞ (Prod.fst : CapFilledCarrier x d n × ℝ → CapFilledCarrier x d n) Set.univ := contMDiff_fst.contMDiffOn
  have hsnd : ContMDiffOn (I.prod R) R ∞ (Prod.snd : CapFilledCarrier x d n × ℝ → ℝ) Set.univ := contMDiff_snd.contMDiffOn
  have hbase : ContMDiffOn J I ∞ (fun u => (β (f u)).1) S :=
    hfst.comp hb (fun _ _ => Set.mem_univ _)
  have htime : ContMDiffOn J R ∞ (fun u => (β (f u)).2) S :=
    hsnd.comp hb (fun _ _ => Set.mem_univ _)
  have hchart : ContMDiffOn J K ∞ (fun u => extChartAt I p.val (β (f u)).1) S :=
    (contMDiffOn_extChartAt (I := I) (n := ∞) (x := p.val)).comp hbase
      (fun u hu => (hdict u hu).1)
  have hproject : ContMDiffOn K (modelWithCornersSelf ℝ (Fin 3 → ℝ)) ∞ tangentialProjectCLM4 Set.univ :=
    tangentialProjectCLM4.contDiff.contDiffOn.contMDiffOn
  have htang := (hproject.comp hchart (fun _ _ => Set.mem_univ _)).contDiffOn
  have ht : ContDiffOn ℝ ∞ (fun u => signedNormal side (β (f u)).2) S := by
    cases side
    · exact htime.contDiffOn.neg
    · exact htime.contDiffOn
  exact (htang.prodMk ht).congr (fun u hu => (hdict u hu).2)

#print axioms actualInteriorToSeam_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
