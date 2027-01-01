import DR01ActualCopySmooth

noncomputable section
set_option autoImplicit false

open Set Function Filter Manifold Topology
open scoped ContDiff Manifold Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01

open GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceActualCapInteriorModel

/-- The original quotient projection is smooth within its literal first
copy, with values in the original filled half-space manifold. At the seam
this uses the same positive collar germ retained in GC01's certificate. -/
theorem actualProjection_contMDiffOn_firstCopy
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (W : GC01Data x d n hn) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    letI := W.atlas
    ContMDiffOn 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) (modelWithCornersEuclideanHalfSpace 4) ∞
      (projection (actualBoundary x d n hn)) (range (inclusion (actualBoundary x d n hn) true)) := by
  let := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let := SourceCapFilledSmoothManifold.capFilledIsManifold x d n hn
  have cert := W.certificate
  unfold ActualDoubleCertificate at cert
  dsimp only at cert
  obtain ⟨ε, hε, γ, Q, hQ, hγ, hInv, hU, he, hA, hAtlas, hK, hT,
    hG, hread, hinverse, hint, hgen, hzero, hrest⟩ := cert
  let B := actualBoundary x d n hn
  let M := ActualAuxiliaryDouble x d n hn
  let IF := modelWithCornersEuclideanHalfSpace 4
  let IB := 𝓘(ℝ, Fin 3 → ℝ)
  let ID := 𝓘(ℝ, (Fin 3 → ℝ) × ℝ)
  let U := range (fun z : ↥(B ×ˢ Ico 0 ε) => γ z.val)
  let e := collarProductHomeomorph B ε γ Q
  let c := fun p : B => collarDoubleEuclideanSeam B U ε hU e he p
    (actualBoundaryPartialChart x d n hn p)
  let := W.atlas
  let : IsManifold ID ∞ M := hA
  let := actualBoundaryChartedSpace x d n hn
  let := actualBoundary_smoothAtlas x d n hn
  rintro q ⟨y, rfl⟩
  let q := inclusion B true y
  let F := range (inclusion B true)
  by_cases hy : y ∈ B
  · let p : B := ⟨y, hy⟩
    let bc := actualBoundaryPartialChart x d n hn p
    let P : M → CapFilledCarrier x d n × ℝ := fun z =>
      ((bc.symm (c p z).1).val, (c p z).2)
    let S := F ∩ (c p).source
    have hqSource : q ∈ (c p).source := (hgen p).2 true
    have hqS : q ∈ S := ⟨⟨y, rfl⟩, hqSource⟩
    have hmax : c p ∈ IsManifold.maximalAtlas ID ∞ M :=
      IsManifold.subset_maximalAtlas (hgen p).1
    have hc : ContMDiffAt ID ID ∞ (c p) q :=
      contMDiffAt_of_mem_maximalAtlas hmax hqSource
    have invread (z : M) (hz : z ∈ S) :
        P z ∈ B ×ˢ Ico 0 ε ∧ projection B z = γ (P z) := by
      have hf : (c p).symm (c p z) ∈ F := by rw [(c p).left_inv hz.2]; exact hz.1
      have hh := hinverse p true (c p z) ((c p).map_source hz.2) hf
      have ht : (c p z).2 ∈ Ico 0 ε := by
        simpa only [signedNormal, Bool.true_eq, ite_true] using hh.2.1
      refine ⟨⟨(bc.symm (c p z).1).property, ht⟩, ?_⟩
      have hh' : z = inclusion B true (γ (P z)) := by
        have h : (c p).symm (c p z) = inclusion B true (γ (P z)) := by
          simpa only [signedNormal, Bool.true_eq, ite_true] using hh.2.2
        rwa [(c p).left_inv hz.2] at h
      exact congrArg (projection B) hh'
    have hfirst : (c p q).1 ∈ bc.target := by
      have hf : (c p).symm (c p q) ∈ F := by rw [(c p).left_inv hqSource]; exact ⟨y, rfl⟩
      exact (hinverse p true (c p q) ((c p).map_source hqSource) hf).1
    have hs1 : ContMDiffAt ID IB ∞ (fun z : M => (c p z).1) q :=
      contDiff_fst.contMDiff.contMDiffAt.comp (f := c p) q hc
    have hs2 : ContMDiffAt ID 𝓘(ℝ, ℝ) ∞ (fun z : M => (c p z).2) q :=
      contDiff_snd.contMDiff.contMDiffAt.comp (f := c p) q hc
    have hbInv : ContMDiffAt IB IB ∞ bc.symm (c p q).1 :=
      contMDiffAt_symm_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas (chart_mem_atlas (Fin 3 → ℝ) p)) hfirst
    have hbVal : ContMDiffAt IB IF ∞ (fun u : Fin 3 → ℝ => (bc.symm u).val)
        (c p q).1 :=
      (actualBoundary_inclusion_smooth x d n hn (bc.symm (c p q).1)).comp
        (f := bc.symm) (c p q).1 hbInv
    have hP : ContMDiffAt ID (IF.prod 𝓘(ℝ, ℝ)) ∞ P q :=
      (hbVal.comp q hs1).prodMk hs2
    have hs : ContMDiffWithinAt ID IF ∞ (fun z => γ (P z)) S q :=
      (hγ (P q) (invread q hqS).1).comp q hP.contMDiffWithinAt
        (fun z hz => (invread z hz).1)
    have hout : ContMDiffWithinAt ID IF ∞ (projection B) S q :=
      hs.congr (fun z hz => (invread z hz).2) (invread q hqS).2
    exact hout.mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds ((c p).open_source.mem_nhds hqSource)))
  · let C := actualDoubleInteriorChart x d n hn true y
    let E := extChartAt IF y
    let T : M → EuclideanSpace ℝ (Fin 4) := fun z => tangentNormalSplit4.symm (C z)
    have hqSource : q ∈ C.source := actualDoubleInteriorChart_center x d n hn true y hy
    have hmem : C ∈ atlas ((Fin 3 → ℝ) × ℝ) M := by
      change C ∈ W.atlas.atlas
      rw [hAtlas]
      exact Or.inr ⟨(true, y), rfl⟩
    have hmax : C ∈ IsManifold.maximalAtlas ID ∞ M :=
      IsManifold.subset_maximalAtlas hmem
    have hsT : ContMDiffAt ID 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ T q :=
      tangentNormalSplit4.symm.contDiff.contMDiff.contMDiffAt.comp (f := C) q
        (contMDiffAt_of_mem_maximalAtlas hmax hqSource)
    have read (z : M) (hz : z ∈ C.source) :
        T z ∈ E.target ∧ projection B z = E.symm (T z) := by
      rw [actualDoubleInteriorChart_source] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      have hcoord := actualDoubleInteriorChart_forward x d n hn true y w hw
      have hT : T (inclusion B true w) = E w := by
        change tangentNormalSplit4.symm (C (inclusion B true w)) = E w
        rw [hcoord, tangentNormalSplit4.symm_apply_apply]
      have hE : w ∈ E.source := by
        simpa only [E, extChartAt_source] using hw.1
      rw [hT]
      exact ⟨E.map_source hE, (E.left_inv hE).symm⟩
    have hs : ContMDiffWithinAt ID IF ∞ (fun z => E.symm (T z)) C.source q :=
      (contMDiffOn_extChartAt_symm (I := IF) (n := ∞) y (T q) (read q hqSource).1).comp
        q hsT.contMDiffWithinAt (fun z hz => (read z hz).1)
    have hout : ContMDiffWithinAt ID IF ∞ (projection B) C.source q :=
      hs.congr (fun z hz => (read z hz).2) (read q hqSource).2
    exact (hout.contMDiffAt (C.open_source.mem_nhds hqSource)).contMDiffWithinAt

#print axioms actualProjection_contMDiffOn_firstCopy

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01
