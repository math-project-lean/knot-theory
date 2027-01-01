import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01Data

noncomputable section
set_option autoImplicit false

open Set Function Filter Manifold Topology
open scoped ContDiff Manifold Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01

open GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceActualCapInteriorModel

/-- The literal positive-copy inclusion is smooth for the original filled
atlas and the same certified GC01 double atlas. The collar and its inverse
are taken from that atlas's certificate. -/
theorem actualFirstCopy_contMDiff
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (W : GC01Data x d n hn) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    letI := W.atlas
    ContMDiff (modelWithCornersEuclideanHalfSpace 4)
      𝓘(ℝ, (Fin 3 → ℝ) × ℝ) ∞ (inclusion (actualBoundary x d n hn) true) := by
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
  let ID := 𝓘(ℝ, (Fin 3 → ℝ) × ℝ)
  let U := range (fun z : ↥(B ×ˢ Ico 0 ε) => γ z.val)
  let e := collarProductHomeomorph B ε γ Q
  let c := fun p : B => collarDoubleEuclideanSeam B U ε hU e he p
    (actualBoundaryPartialChart x d n hn p)
  let := W.atlas
  let : IsManifold ID ∞ M := hA
  intro y
  by_cases hy : y ∈ B
  · let p : B := ⟨y, hy⟩
    let inv := collarInverseMap B ε γ Q
    let E := extChartAt IF y
    let T : CapFilledCarrier x d n → (Fin 3 → ℝ) × ℝ := fun q =>
      (tangentialProjectCLM4 (E (inv q).1), (inv q).2)
    have hz : (y, (0 : ℝ)) ∈ B ×ˢ Ico 0 ε := ⟨hy, le_refl 0, hε⟩
    have hyU : y ∈ U := ⟨⟨(y, 0), hz⟩, hzero p⟩
    have inv0 : inv y = (y, (0 : ℝ)) :=
      collarInverseMap_eq_of_image B ε γ Q hQ (y, 0) hz y (hzero p)
    have hsInv : ContMDiffAt IF (IF.prod 𝓘(ℝ, ℝ)) ∞ inv y :=
      (hInv y hyU).contMDiffAt (hU.mem_nhds hyU)
    have hsE : ContMDiffAt IF 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ E (inv y).1 := by
      simpa only [inv0] using (contMDiffAt_extChartAt (I := IF) (n := ∞) (x := y))
    have hsT : ContMDiffAt IF ID ∞ T y := by
      have hf := (tangentialProjectCLM4.contDiff.contMDiff.contMDiffAt.comp
        y (hsE.comp y hsInv.fst)).prodMk hsInv.snd
      rw [← modelWithCornersSelf_prod] at hf
      rw [chartedSpaceSelf_prod] at hf
      exact hf
    have read (q : CapFilledCarrier x d n) (hq : q ∈ U)
        (hb : (inv q).1 ∈ (chartAt (EuclideanHalfSpace 4) y).source) :
        inclusion B true q ∈ (c p).source ∧ c p (inclusion B true q) = T q := by
      have hi := collarInverseMap_mem_and_right_inverse B ε γ Q hQ q hq
      let b : B := ⟨(inv q).1, hi.1.1⟩
      have hb' : b ∈ (actualBoundaryPartialChart x d n hn p).source := hb
      have hh := hread p b true (inv q).2 hi.1.2
      have hq' : γ (b.val, (inv q).2) = q := hi.2
      refine ⟨?_, ?_⟩
      · simpa only [hq'] using hh.1.mpr hb'
      · calc
          c p (inclusion B true q) =
              (actualBoundaryPartialChart x d n hn p b, (inv q).2) := by
            simpa only [hq', signedNormal, Bool.true_eq, ite_true] using hh.2
          _ = T q := by
            apply Prod.ext
            · funext i
              exact actualBoundaryPartialChart_forward x d n hn p b hb' i
            · rfl
    have hyChart : (inv y).1 ∈ (chartAt (EuclideanHalfSpace 4) y).source := by
      simpa only [inv0] using mem_chart_source (EuclideanHalfSpace 4) y
    have hyread := read y hyU hyChart
    have hmax : c p ∈ IsManifold.maximalAtlas ID ∞ M :=
      IsManifold.subset_maximalAtlas (hgen p).1
    have htar : T y ∈ (c p).target := by
      rw [← hyread.2]
      exact (c p).map_source hyread.1
    have hs := (contMDiffAt_symm_of_mem_maximalAtlas hmax htar).comp y hsT
    apply hs.congr_of_eventuallyEq
    have hnear : ∀ᶠ q in 𝓝 y, (inv q).1 ∈ (chartAt (EuclideanHalfSpace 4) y).source :=
      hsInv.continuousAt.fst.eventually
        ((chartAt (EuclideanHalfSpace 4) y).open_source.mem_nhds hyChart)
    filter_upwards [hU.mem_nhds hyU, hnear] with q hq hb
    have hh := read q hq hb
    change inclusion B true q = (c p).symm (T q)
    rw [← hh.2, (c p).left_inv hh.1]
  · let C := actualDoubleInteriorChart x d n hn true y
    let E := extChartAt IF y
    let T : CapFilledCarrier x d n → (Fin 3 → ℝ) × ℝ :=
      fun q => tangentNormalSplit4 (E q)
    let V := (chartAt (EuclideanHalfSpace 4) y).source ∩ Bᶜ
    have hyV : y ∈ V := ⟨mem_chart_source _ _, hy⟩
    have hV : IsOpen V := (chartAt (EuclideanHalfSpace 4) y).open_source.inter
      (actualBoundary_closed x d n hn).isOpen_compl
    have hmem : C ∈ atlas ((Fin 3 → ℝ) × ℝ) M := by
      change C ∈ W.atlas.atlas
      rw [hAtlas]
      exact Or.inr ⟨(true, y), rfl⟩
    have hmax : C ∈ IsManifold.maximalAtlas ID ∞ M :=
      IsManifold.subset_maximalAtlas hmem
    have hsT : ContMDiffAt IF ID ∞ T y :=
      tangentNormalSplit4.contDiff.contMDiff.contMDiffAt.comp y
        (contMDiffAt_extChartAt (I := IF) (n := ∞) (x := y))
    have read (q : CapFilledCarrier x d n) (hq : q ∈ V) :
        inclusion B true q ∈ C.source ∧ C (inclusion B true q) = T q := by
      refine ⟨?_, actualDoubleInteriorChart_forward x d n hn true y q hq⟩
      rw [actualDoubleInteriorChart_source]
      exact ⟨q, hq, rfl⟩
    have hyread := read y hyV
    have htar : T y ∈ C.target := by
      rw [← hyread.2]
      exact C.map_source hyread.1
    apply ((contMDiffAt_symm_of_mem_maximalAtlas hmax htar).comp y hsT).congr_of_eventuallyEq
    filter_upwards [hV.mem_nhds hyV] with q hq
    have hh := read q hq
    change inclusion B true q = C.symm (T q)
    rw [← hh.2, C.left_inv hh.1]

#print axioms actualFirstCopy_contMDiff

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01
