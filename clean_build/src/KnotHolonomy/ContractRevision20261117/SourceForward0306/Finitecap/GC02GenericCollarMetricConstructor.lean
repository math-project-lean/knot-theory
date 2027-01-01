import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC02GenericFiniteMetric
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open Set Filter Bundle Manifold
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC02

variable {E H M F K B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace K] (J : ModelWithCorners ℝ F K) [TopologicalSpace B] [ChartedSpace K B]
  [IsManifold J ∞ B] [CompactSpace B] [T2Space B]

/-- The supplied collar carries geometry, not a metric: its unchanged
base and signed time form a bismooth product on a fixed positive radius. -/
structure SignedProductCollarData where
  toProduct : OpenPartialHomeomorph M (B × ℝ)
  radius : ℝ
  radius_pos : 0 < radius
  target_eq : toProduct.target = {z : B × ℝ | |z.2| < radius}
  smooth : ContMDiffOn I (J.prod 𝓘(ℝ,ℝ)) ∞ toProduct toProduct.source
  smooth_inv : ContMDiffOn (J.prod 𝓘(ℝ,ℝ)) I ∞ toProduct.symm toProduct.target

/-- A product correction of the finite background, using only the specified
collar and a tangential metric produced from finite charts on the base.
The inner radius is explicit; past the original radius the original tensor
is unchanged on an open neighborhood. -/
theorem exists_genericCollarProductMetric
    (C : SignedProductCollarData (M := M) (B := B) I J)
    (g₀ : FibreTensor (M := M) I)
    (hgsm : ChartSmoothTensorOn I g₀ univ)
    (hgsymm : ∀ q u v, g₀ q u v = g₀ q v u)
    (hgpos : ∀ q v, v ≠ 0 → 0 < g₀ q v v) :
    ∃ (t : Finset B) (w : SmoothPartitionOfUnity t J B univ),
      w.IsSubordinate (fun i : t => (chartAt K i.val).source) ∧
      let hB := finiteSeedTensor J (finiteMetricSeed F) w
      ChartSmoothTensorOn J hB univ ∧
      (∀ q u v, hB q u v = hB q v u) ∧
      (∀ q v, v ≠ 0 → 0 < hB q v v) ∧
      ∃ g : FibreTensor (M := M) I,
        ChartSmoothTensorOn I g univ ∧
        (∀ q u v, g q u v = g q v u) ∧
        (∀ q v, v ≠ 0 → 0 < g q v v) ∧
        (∀ q ∈ C.toProduct.source, |(C.toProduct q).2| ≤ C.radius / 2 →
          g q = genericSignedCollarProductPullback I J C.toProduct hB q) ∧
        ∀ᶠ q in nhdsSet C.toProduct.sourceᶜ, g q = g₀ q := by
  let ε := C.radius
  have hε := C.radius_pos
  let Φ := C.toProduct
  have hΦ := C.smooth
  have hinv := C.smooth_inv
  obtain ⟨t,w,hw,hBsm,hBsymm,hBpos⟩ := exists_genericFiniteChartMetric J (M := B)
  let hB := finiteSeedTensor J (finiteMetricSeed F) w
  let gp := genericSignedCollarProductPullback I J Φ hB
  have hpsm : ChartSmoothTensorOn I gp Φ.source :=
    genericSignedCollarProductPullback_chartSmooth I J Φ hΦ (finiteMetricSeed F) w hw
  let L : Set (B × ℝ) := univ ×ˢ Icc (-(ε / 2)) (ε / 2)
  let S : Set M := Φ.symm '' L
  have hLt : L ⊆ Φ.target := by
    intro y hy
    change y ∈ C.toProduct.target
    rw [C.target_eq]
    have hy' : |y.2| ≤ ε / 2 := abs_le.mpr hy.2
    exact lt_of_le_of_lt hy' (by change ε / 2 < ε; change 0 < ε at hε; linarith)
  have hScomp : IsCompact S :=
    (isCompact_univ.prod isCompact_Icc).image_of_continuousOn (Φ.continuousOn_invFun.mono hLt)
  have hSs : S ⊆ Φ.source := by
    rintro q ⟨y,hy,rfl⟩
    exact Φ.map_target (hLt hy)
  have hdisj : Disjoint Φ.sourceᶜ S := Set.disjoint_left.mpr (fun _ hq hqS => hq (hSs hqS))
  obtain ⟨χ,hχ0,hχ1,hχrange⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (n := ⊤) I Φ.open_source.isClosed_compl hScomp.isClosed hdisj
  let g := collarBlend I χ g₀ gp
  refine ⟨t,w,hw,hBsm,hBsymm,hBpos,g,
    collarBlend_chartSmooth I Φ.source Φ.open_source χ χ.contMDiff hχ0 g₀ gp hgsm hpsm,?_,?_,?_,?_⟩
  · intro q u v
    have hpsymm : gp q u v = gp q v u := by
      simp only [gp,genericSignedCollarProductPullback_apply]
      rw [hBsymm _ (genericSignedCollarTangentProduct I J Φ q u).1
        (genericSignedCollarTangentProduct I J Φ q v).1,
        mul_comm (genericSignedCollarTangentProduct I J Φ q u).2
          (genericSignedCollarTangentProduct I J Φ q v).2]
    simp only [g,collarBlend,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    rw [hgsymm q u v,hpsymm]
  · intro q v hv
    apply collarBlend_pos I χ g₀ gp q (hχrange q) v hv (hgpos q v hv)
    intro hnonzero
    have hq : q ∈ Φ.source := by
      by_contra hq
      apply hnonzero
      exact Filter.EventuallyEq.eq_of_nhds (f := (fun p => χ p)) (g := (fun _ => (0 : ℝ)))
        (hχ0.filter_mono (nhds_le_nhdsSet hq))
    exact genericSignedCollarProductPullback_pos I J Φ hΦ hinv hB hBpos q hq v hv
  · intro q hq hs
    have hqS : q ∈ S := ⟨Φ q, ⟨mem_univ _, abs_le.mp hs⟩, Φ.left_inv hq⟩
    have h1 : χ q = 1 :=
      Filter.EventuallyEq.eq_of_nhds (f := (fun p => χ p)) (g := (fun _ => (1 : ℝ)))
        (hχ1.filter_mono (nhds_le_nhdsSet hqS))
    exact collarBlend_eq_right I χ g₀ gp q h1
  · exact hχ0.mono (fun q h0 => collarBlend_eq_left I χ g₀ gp q h0)

#print axioms exists_genericCollarProductMetric
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC02
