import KnotHolonomy.ProofExecution20261113.CompletionOrientedNormalFrame

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 19000
set_option synthInstance.maxHeartbeats 1240000

open Set Function Filter Bundle Manifold Topology
open scoped Topology ContDiff Manifold InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113

namespace KnotHolonomy.ProofExecution20261113.OriginalQuadraticMetricsGlueByASmoothPartition

section
variable {P : Type} [TopologicalSpace P] [ChartedSpace (Model 4) P]
  [IsManifold (𝓡 4) ∞ P]

-- Lift a constant model vector through the derivative of the inverse chart.
-- The within derivative is used only to invoke the tangent map theorem.
set_option maxHeartbeats 900000 in
private theorem chartQuadratic
    (A : ∀ p : P, TangentSpace (𝓡 4) p →L[ℝ] TangentSpace (𝓡 4) p →L[ℝ] ℝ)
    (hA : ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) P => A t.proj t.2 t.2))
    (a : P) (w : Model 4) :
    let e := extChartAt (𝓡 4) a
    let D := fun x : Model 4 => mfderiv 𝓘(ℝ, Model 4) (𝓡 4) e.symm x
    let W := fun x : Model 4 => (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w
    ContDiffOn ℝ ∞ (fun x => A (e.symm x) (D x (W x)) (D x (W x))) e.target := by
  intro e D W
  have ho : IsOpen e.target := isOpen_extChartAt_target a
  have he : ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 4) ∞ e.symm e.target :=
    contMDiffOn_extChartAt_symm a
  let c : Model 4 → TangentBundle 𝓘(ℝ, Model 4) (Model 4) :=
    fun x => ⟨x, W x⟩
  have hc : ContMDiffOn 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 4).tangent ∞ c e.target := by
    apply (contMDiffOn_vectorSpace_iff_contDiffOn (V := W)).mpr
    exact contDiffOn_const (c := w)
  have ht := he.contMDiffOn_tangentMapWithin (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)
    ho.uniqueMDiffOn
  have htc := ht.comp hc (fun _ hx => hx)
  apply (hA.comp_contMDiffOn htc).contDiffOn.congr
  intro x hx
  let L := mfderivWithin 𝓘(ℝ, Model 4) (𝓡 4) e.symm e.target x
  change A (e.symm x) (D x (W x)) (D x (W x)) =
    A (e.symm x) (L (W x)) (L (W x))
  have hL : L = D x := mfderivWithin_of_mem_nhds (ho.mem_nhds hx)
  rw [hL]

-- Polarization recovers all mixed coordinate coefficients, including
-- on chart targets which meet more than one of the given open sets.
set_option maxHeartbeats 900000 in
private theorem smoothCoefficients
    (A : ∀ p : P, TangentSpace (𝓡 4) p →L[ℝ] TangentSpace (𝓡 4) p →L[ℝ] ℝ)
    (hsym : ∀ p u v, A p u v = A p v u)
    (hA : ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) P => A t.proj t.2 t.2))
    (a : P) (i j : Fin 4) :
    ContDiffOn ℝ ∞
      (fun x : Model 4 => A ((extChartAt (𝓡 4) a).symm x)
        (chartFrame a x i) (chartFrame a x j))
      (extChartAt (𝓡 4) a).target := by
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  have h := ((chartQuadratic A hA a (b i + b j)).sub
    (chartQuadratic A hA a (b i))).sub (chartQuadratic A hA a (b j))
  apply (h.mul (contDiffOn_const (c := (2 : ℝ)⁻¹))).congr
  intro x _
  let p := (extChartAt (𝓡 4) a).symm x
  let u := chartFrame a x i
  let v := chartFrame a x j
  have hadd : mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (extChartAt (𝓡 4) a).symm x
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (b i + b j)) = u + v := by
    rw [map_add, map_add]
    rfl
  rw [hadd]
  change A p u v =
    ((A p (u + v) (u + v) - A p u u) - A p v v) * (2 : ℝ)⁻¹
  simp only [map_add, add_apply, hsym p v u]
  ring

-- No assumptions about Q are made at points over the complement of U.
-- The pulled back weight is identically zero near each such point.
set_option maxHeartbeats 900000 in
private theorem supportedQuadratic
    (U : Set P) (w : P → ℝ) (Q : TangentBundle (𝓡 4) P → ℝ)
    (ho : IsOpen U) (hw : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ w)
    (hs : tsupport w ⊆ U)
    (hQ : ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞ Q
      ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' U)) :
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun x : TangentBundle (𝓡 4) P => w x.proj * Q x) := by
  intro x
  have hπ : ContMDiff (𝓡 4).tangent (𝓡 4) ∞
      (fun y : TangentBundle (𝓡 4) P => y.proj) := contMDiff_proj _
  by_cases hp : x.proj ∈ U
  · have hU : (Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' U ∈ 𝓝 x :=
      hπ.continuous.continuousAt.preimage_mem_nhds (ho.mem_nhds hp)
    exact ((hw.comp hπ) x).mul (hQ.contMDiffAt hU)
  · have hz : w =ᶠ[𝓝 x.proj] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp (fun h => hp (hs h))
    apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    have h0 : ∀ᶠ y in 𝓝 x, w y.proj = 0 := (hπ x).continuousAt.eventually hz
    filter_upwards [h0] with y hy
    exact (congrArg (fun t : ℝ => t * Q y) hy).trans (zero_mul _)

-- A single finite set of indices suffices on a neighborhood of the base
-- point. It also works on the whole inverse image of this neighborhood.
set_option maxHeartbeats 900000 in
private theorem locallyFiniteQuadratic
    {ι : Type} (ρ : SmoothPartitionOfUnity ι (𝓡 4) P univ)
    (Q : ι → TangentBundle (𝓡 4) P → ℝ)
    (hs : ∀ i, ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun x : TangentBundle (𝓡 4) P => ρ i x.proj * Q i x)) :
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun x : TangentBundle (𝓡 4) P =>
        ∑ i ∈ ρ.finsupport x.proj, ρ i x.proj * Q i x) := by
  classical
  intro x
  let s := ρ.fintsupport x.proj
  have hπ : ContMDiff (𝓡 4).tangent (𝓡 4) ∞
      (fun y : TangentBundle (𝓡 4) P => y.proj) := contMDiff_proj _
  have hnear : ∀ᶠ y in 𝓝 x, ρ.finsupport y.proj ⊆ s :=
    (hπ x).continuousAt.eventually (ρ.eventually_finsupport_subset x.proj)
  have hsum : ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun y : TangentBundle (𝓡 4) P => ∑ i ∈ s, ρ i y.proj * Q i y) := by
    apply contMDiff_finsetSum
    intro i _
    exact hs i
  apply (hsum x).congr_of_eventuallyEq
  filter_upwards [hnear] with y hy
  apply Finset.sum_subset hy
  intro i _ hi
  have hz : ρ i y.proj = 0 := by
    by_contra hne
    exact hi ((ρ.mem_finsupport y.proj).mpr (mem_support.mpr hne))
  exact (congrArg (fun t : ℝ => t * Q i y) hz).trans (zero_mul _)

end

-- Subordination is used twice: to avoid imposing any conditions on
-- inactive tensors, and to make the extension by zero smooth there.
set_option maxHeartbeats 900000 in
theorem quadratic_metrics_glue_by_a_smooth_partition :
∀ (P : Type) [TopologicalSpace P] [ChartedSpace (Model 4) P]
    [IsManifold (𝓡 4) ∞ P] [T2Space P] [SecondCountableTopology P]
    (ι : Type) (V : ι → Set P),
  (∀ i, IsOpen (V i)) → univ ⊆ ⋃ i, V i →
  ∀ B : ∀ i : ι, ∀ p : P,
      TangentSpace (𝓡 4) p →L[ℝ] TangentSpace (𝓡 4) p →L[ℝ] ℝ,
    (∀ i, ∀ p ∈ V i, ∀ u v : TangentSpace (𝓡 4) p, B i p u v = B i p v u) →
    (∀ i, ∀ p ∈ V i, ∀ u : TangentSpace (𝓡 4) p, u ≠ 0 → 0 < B i p u u) →
    (∀ i, ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) P => B i t.proj t.2 t.2)
      ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' V i)) →
    ∃ g : SmoothMetric (n := 4) P,
      ∀ (p : P) (u v : TangentSpace (𝓡 4) p) (b : ℝ),
        (∀ i, p ∈ V i → B i p u v = b) → g.tensor p u v = b := by
  intro P _ _ _ _ _ ι V ho hc B hs hp hQ
  classical
  let : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace (Model 4) P
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (𝓡 4) isClosed_univ V ho hc
  let A : ∀ p : P, TangentSpace (𝓡 4) p →L[ℝ] TangentSpace (𝓡 4) p →L[ℝ] ℝ :=
    fun p => ∑ᶠ i, ρ i p • B i p
  have heval (p : P) (u v : TangentSpace (𝓡 4) p) :
      A p u v = ∑ i ∈ ρ.finsupport p, ρ i p * B i p u v := by
    have h := ρ.sum_finsupport_smul_eq_finsum p (fun i _ => B i p)
    rw [show A p = _ from h.symm]
    simp only [sum_apply, smul_apply, smul_eq_mul]
  have hmem (p : P) (i : ι) (hi : i ∈ ρ.finsupport p) : p ∈ V i := by
    have hne : ρ i p ≠ 0 := (ρ.mem_finsupport p).mp hi
    exact hρ i (subset_tsupport _ (mem_support.mpr hne))
  have hsym (p : P) (u v : TangentSpace (𝓡 4) p) : A p u v = A p v u := by
    rw [heval, heval]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hs i p (hmem p i hi) u v]
  have hpos (p : P) (u : TangentSpace (𝓡 4) p) (hu : u ≠ 0) :
      0 < A p u u := by
    rw [heval]
    obtain ⟨j, hj⟩ := ρ.exists_pos_of_mem (mem_univ p)
    have hj' : j ∈ ρ.finsupport p :=
      (ρ.mem_finsupport p).mpr (mem_support.mpr hj.ne')
    exact Finset.sum_pos'
      (fun i hi => mul_nonneg (ρ.nonneg i p) (hp i p (hmem p i hi) u hu).le)
      ⟨j, hj', mul_pos hj (hp j p (hmem p j hj') u hu)⟩
  have hsm : ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) P => A t.proj t.2 t.2) := by
    simp only [heval]
    apply locallyFiniteQuadratic ρ (fun i t => B i t.proj t.2 t.2)
    intro i
    exact supportedQuadratic (V i) (ρ i) _ (ho i) (ρ i).contMDiff (hρ i) (hQ i)
  refine ⟨⟨A, hsym, hpos, smoothCoefficients A hsym hsm⟩, ?_⟩
  intro p u v b hb
  change A p u v = b
  rw [heval]
  calc
    _ = ∑ i ∈ ρ.finsupport p, ρ i p * b := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hb i (hmem p i hi)]
    _ = b := by rw [← Finset.sum_mul, ρ.sum_finsupport p (mem_univ p), one_mul]

private theorem checkedExpected :
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace (Model 4) P]
    [IsManifold (𝓡 4) ∞ P] [T2Space P] [SecondCountableTopology P]
    (ι : Type) (V : ι → Set P),
  (∀ i, IsOpen (V i)) → univ ⊆ ⋃ i, V i →
  ∀ B : ∀ i : ι, ∀ p : P,
      TangentSpace (𝓡 4) p →L[ℝ] TangentSpace (𝓡 4) p →L[ℝ] ℝ,
    (∀ i, ∀ p ∈ V i, ∀ u v : TangentSpace (𝓡 4) p, B i p u v = B i p v u) →
    (∀ i, ∀ p ∈ V i, ∀ u : TangentSpace (𝓡 4) p, u ≠ 0 → 0 < B i p u u) →
    (∀ i, ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) P => B i t.proj t.2 t.2)
      ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' V i)) →
    ∃ g : SmoothMetric (n := 4) P,
      ∀ (p : P) (u v : TangentSpace (𝓡 4) p) (b : ℝ),
        (∀ i, p ∈ V i → B i p u v = b) → g.tensor p u v = b := quadratic_metrics_glue_by_a_smooth_partition

end KnotHolonomy.ProofExecution20261113.OriginalQuadraticMetricsGlueByASmoothPartition
