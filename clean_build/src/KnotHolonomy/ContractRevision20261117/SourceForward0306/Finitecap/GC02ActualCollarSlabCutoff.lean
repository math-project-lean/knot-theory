import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC02ActualDoubleFiniteTensor
noncomputable section
set_option autoImplicit false
open Set Filter Bundle Manifold
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC02
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel

/-- A smooth scalar cutoff for the original signed collar of the specified atlas.
It equals one near the entire two-sided closed subslab, and zero near the
complement of the original full collar, not merely pointwise at its edge. -/
theorem actualCollarSlab_cutoff {x : TargetSpectralPoint}
    {d : SourceEndpointContracts.SourceWorkingDisk x} {n : ℕ} {hn : 0 < n}
    (W : GC01Data x d n hn) :
    let B := actualBoundary x d n hn
    let M := ActualAuxiliaryDouble x d n hn
    letI := W.atlas
    ∃ ε : ℝ, 0 < ε ∧ ∃ γ : CapFilledCarrier x d n × ℝ → CapFilledCarrier x d n,
    ∃ c : B → OpenPartialHomeomorph M DoubleCoordinates,
      (∀ p : B, c p ∈ W.atlas.atlas) ∧
      (∀ (p b : B) (side : Bool) (t : ℝ), t ∈ Ico 0 ε →
        let q := inclusion B side (γ (b.val,t))
        (q ∈ (c p).source ↔ b ∈ (actualBoundaryPartialChart x d n hn p).source) ∧
        c p q = (actualBoundaryPartialChart x d n hn p b,signedNormal side t)) ∧
      let U := projection B ⁻¹' range (fun z : ↥(B ×ˢ Ico 0 ε) => γ z.val)
      let K := projection B ⁻¹' (γ '' (B ×ˢ Icc 0 (ε / 2)))
      IsOpen U ∧ IsCompact K ∧ K ⊆ U ∧
      (∀ q : M, reflection B q ∈ K ↔ q ∈ K) ∧
      (∀ b : B, ∀ side, ∀ t ∈ Icc 0 (ε / 2), inclusion B side (γ (b.val,t)) ∈ K) ∧
      ∃ χ : M → ℝ, ContMDiff DoubleModel 𝓘(ℝ,ℝ) ∞ χ ∧
        (∀ᶠ q in nhdsSet K, χ q = 1) ∧ (∀ᶠ q in nhdsSet Uᶜ, χ q = 0) ∧
        ∀ q, χ q ∈ Icc 0 1 := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  letI := SourceCapFilledCompact.capFilled_compactSpace x d n hn
  letI := SourceCapFilledHausdorff.capFilled_t2Space x d n
  have H := W.certificate
  unfold ActualDoubleCertificate at H
  dsimp only at H
  obtain ⟨ε,hε,γ,H,hH,hf,hi,hU,he,hA,hAeq,hK,hT,hG,hc,hinv,hint,hgen,hzero,hrest⟩ := H
  let B := actualBoundary x d n hn
  let M := ActualAuxiliaryDouble x d n hn
  let U₀ := range (fun z : ↥(B ×ˢ Ico 0 ε) => γ z.val)
  let U : Set M := projection B ⁻¹' U₀
  let K : Set M := projection B ⁻¹' (γ '' (B ×ˢ Icc 0 (ε / 2)))
  let e := collarProductHomeomorph B ε γ H
  let c := fun p : B => collarDoubleEuclideanSeam B U₀ ε hU e he p (actualBoundaryPartialChart x d n hn p)
  have hsmall : Icc 0 (ε / 2) ⊆ Ico 0 ε :=
    fun _ ht => ⟨ht.1, lt_of_le_of_lt ht.2 (by linarith)⟩
  have hprod : B ×ˢ Icc 0 (ε / 2) ⊆ B ×ˢ Ico 0 ε :=
    fun _ hz => ⟨hz.1, hsmall hz.2⟩
  have hcompact : IsCompact (γ '' (B ×ˢ Icc 0 (ε / 2))) :=
    (((actualBoundary_closed x d n hn).isCompact).prod isCompact_Icc).image_of_continuousOn
      (hf.continuousOn.mono hprod)
  have hKU : K ⊆ U := by
    rintro q ⟨z,hz,hq⟩
    exact ⟨⟨z,hprod hz⟩,hq⟩
  letI := W.atlas
  letI : IsManifold DoubleModel ∞ M := hA
  letI : CompactSpace M := hK
  letI : T2Space M := hT
  have hu : IsOpen U := hU.preimage (projection_continuous B)
  have hk : IsClosed K := hcompact.isClosed.preimage (projection_continuous B)
  have hdisj : Disjoint Uᶜ K := Set.disjoint_left.mpr (fun _ hq hqK => hq (hKU hqK))
  obtain ⟨χ,hχ0,hχ1,hχrange⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (n := ⊤) DoubleModel hu.isClosed_compl hk hdisj
  refine ⟨ε,hε,γ,c,(fun p => (hgen p).1),hc,hu,hk.isCompact,hKU,?_,?_,χ,χ.contMDiff,hχ1,hχ0,hχrange⟩
  · intro q
    obtain ⟨side,z,rfl⟩ := every_point_on_original_copy B q
    rw [reflection_inclusion]
    rfl
  · intro b side t ht
    exact ⟨(b.val,t),⟨b.property,ht⟩,rfl⟩

#print axioms actualCollarSlab_cutoff
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC02
