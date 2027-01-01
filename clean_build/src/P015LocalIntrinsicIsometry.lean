import P015MetricDistanceDenseExtension

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Filter Manifold
open scoped ContDiff Topology Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41MetricTransport
open GG02

variable {E H M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
  [LocallyCompactSpace M] [T2Space M] [SigmaCompactSpace M] [FirstCountableTopology M]
  (G : ∀ q : M, TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)

/-- A genuine partial homeomorphism that is a regular tensor isometry preserves
the original full intrinsic distance locally, including every filled-axis
endpoint. The supplied removal equality is used on its actual source and target. -/
theorem local_intrinsic_isometry_of_regular_tensor
    (hpos : ∀ q, ∀ v : TangentSpace I q, v≠0 → 0<G q v v)
    (hcont : Continuous (fun z : TangentBundle I M => G z.proj z.2 z.2))
    (R : Set M) (hR : Dense R)
    (hremove : ∀ (U : Set M), IsOpen U → ∀ a∈R, ∀ b∈R,
      ambientIntrinsic I G (U∩R) a b = ambientIntrinsic I G U a b)
    (e : OpenPartialHomeomorph M M)
    (hf : ∀ q∈e.source, q∈R → ContMDiffAt I I ∞ e q)
    (hmetric : ∀ q∈e.source, q∈R → ∀ u v : TangentSpace I q,
      G (e q) (mfderiv I I e q u) (mfderiv I I e q v) = G q u v)
    (hi : ∀ q∈e.target, q∈R → ContMDiffAt I I ∞ e.symm q)
    (himetric : ∀ q∈e.target, q∈R → ∀ u v : TangentSpace I q,
      G (e.symm q) (mfderiv I I e.symm q u) (mfderiv I I e.symm q v) = G q u v)
    (hpres : ∀ q∈e.source, q∈R → e q∈R)
    (p : M) (hp : p∈e.source) :
    ∃ W : Set M, IsOpen W ∧ p∈W ∧ W⊆e.source ∧
      ∀ a∈W, ∀ b∈W,
        ambientIntrinsic I G univ (e a) (e b) = ambientIntrinsic I G univ a b := by
  obtain ⟨V₀,oV₀,pV₀,hV₀,hlocal₀⟩ :=
    relative873_nearby_all_pairs I G hpos hcont p e.source e.open_source hp
  obtain ⟨V₁,oV₁,pV₁,hV₁,hlocal₁⟩ :=
    relative873_nearby_all_pairs I G hpos hcont (e p) e.target e.open_target (e.map_source hp)
  let W : Set M := V₀∩(e.source∩e⁻¹'V₁)
  have oW : IsOpen W := oV₀.inter (e.continuousOn.isOpen_inter_preimage e.open_source oV₁)
  have pW : p∈W := ⟨pV₀,hp,pV₁⟩
  have hWs : W⊆e.source := fun _ h => h.2.1
  refine ⟨W,oW,pW,hWs,?_⟩
  apply ambientIntrinsic_dense_extension I G hpos hcont W oW R hR e
    (e.continuousOn.mono hWs)
  intro a ha har b hb hbr
  have hfa : e a∈R := hpres a ha.2.1 har
  have hfb : e b∈R := hpres b hb.2.1 hbr
  apply le_antisymm
  · calc
      ambientIntrinsic I G univ (e a) (e b) ≤
          ambientIntrinsic I G (e.source∩R) a b :=
        ambientIntrinsic_map_le I I G G e
          (fun q hq => hf q hq.1 hq.2)
          (fun q hq => hmetric q hq.1 hq.2)
          (fun _ _ => mem_univ _) a b
      _ = ambientIntrinsic I G e.source a b := hremove e.source e.open_source a har b hbr
      _ = ambientIntrinsic I G univ a b :=
        ((hlocal₀ univ (subset_univ _) a ha.1 b hb.1).2).symm
  · have hle : ambientIntrinsic I G univ (e.symm (e a)) (e.symm (e b)) ≤
        ambientIntrinsic I G (e.target∩R) (e a) (e b) :=
      ambientIntrinsic_map_le I I G G e.symm
        (fun q hq => hi q hq.1 hq.2)
        (fun q hq => himetric q hq.1 hq.2)
        (fun _ _ => mem_univ _) (e a) (e b)
    rw [e.left_inv ha.2.1,e.left_inv hb.2.1] at hle
    calc
      ambientIntrinsic I G univ a b ≤ ambientIntrinsic I G (e.target∩R) (e a) (e b) := hle
      _ = ambientIntrinsic I G e.target (e a) (e b) :=
        hremove e.target e.open_target (e a) hfa (e b) hfb
      _ = ambientIntrinsic I G univ (e a) (e b) :=
        ((hlocal₁ univ (subset_univ _) (e a) ha.2.2 (e b) hb.2.2).2).symm

#print axioms local_intrinsic_isometry_of_regular_tensor

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41MetricTransport
