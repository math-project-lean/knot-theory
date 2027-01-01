import Joint1102GC12SameCoverGC10

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC12
open GC02 GC03 GC04 GC06 GC07

universe u
variable {E F M B : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [CompactSpace M] [T2Space M]
  [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℝ,F) ∞ B] [CompactSpace B] [T2Space B]
variable {m : ℕ}
local notation "I" => 𝓘(ℝ,E)
local notation "J" => 𝓘(ℝ,F)
local notation "V" => Coord m
local notation "Iv" => 𝓘(ℝ,V)
local notation "Ir" => 𝓘(ℝ,ℝ)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [CompactSpace M] [T2Space M] in
theorem originalNativeMetricSquare1104 (G : FibreTensor (M:=M) I)
    (c : OpenPartialHomeomorph M V) (z v : V) :
    metricSquare (nativeChartMatrix I G c) z v =
      G (c.symm z) (mfderiv Iv I c.symm z v) (mfderiv Iv I c.symm z v) := by
  let T : TangentSpace Iv z →L[ℝ] TangentSpace I (c.symm z) := mfderiv Iv I c.symm z
  have hv : T v = ∑ i : Fin m, v i • T (axisVector i) := by
    calc
      T v = T (∑ i : Fin m, v i • axisVector i) := congrArg T (axis_decomp v).symm
      _ = _ := by simp only [map_sum,map_smul]
  let Gz := G (c.symm z)
  change metricSquare (nativeChartMatrix I G c) z v = Gz (T v) (T v)
  calc
    _ = ∑ i : Fin m, v i * Gz (T (axisVector i)) (T v) := by
      rw [hv]
      unfold metricSquare
      simp only [map_sum,map_smul,smul_eq_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      change v i * Gz (T (axisVector i)) (T (axisVector j)) * v j =
        v i * (v j * Gz (T (axisVector i)) (T (axisVector j)))
      ring
    _ = _ := by
      have h : Gz (T v) = ∑ i : Fin m, v i • Gz (T (axisVector i)) := by
        rw [hv]
        simp only [map_sum,map_smul]
      calc
        _ = ((∑ i : Fin m, v i • Gz (T (axisVector i))) :
              TangentSpace I (c.symm z) →L[ℝ] ℝ) (T v) := by
          simp only [sum_apply,smul_apply,smul_eq_mul]
        _ = _ := congrArg (fun U : TangentSpace I (c.symm z) →L[ℝ] ℝ => U (T v)) h.symm

/-- Projection written in the original ordinary chart; it is not a chart
change or an isometry. Only the selected open rectangle is used. -/
def originalCoordinatePrZero1104 (c : OpenPartialHomeomorph M V)
    (Φ : OpenPartialHomeomorph M (B × ℝ)) (z : V) : V :=
  c (prZero1102 Φ (c.symm z))

def originalCoordinateHeight1104 (c : OpenPartialHomeomorph M V)
    (Φ : OpenPartialHomeomorph M (B × ℝ)) (z : V) : ℝ :=
  (Φ (c.symm z)).2

omit [CompactSpace M] [T2Space M] in
theorem originalCollarCoordinateMetric1104
    (e : OrdinaryChart (M:=M) I m)
    (C : SignedProductCollarData (M:=M) (B:=B) I J)
    (G : FibreTensor (M:=M) I) (hB : FibreTensor (M:=B) J)
    (pull : ∀ q ∈ C.toProduct.source,
      G q = genericSignedCollarProductPullback I J C.toProduct hB q)
    (R : Set M) (oR : IsOpen R) (re : R ⊆ e.chart.source)
    (rΦ : R ⊆ C.toProduct.source) (st : MapsTo (prZero1102 C.toProduct) R R) :
    let K := e.chart '' R
    let g := nativeChartMatrix I G e.chart
    let Q := originalCoordinatePrZero1104 e.chart C.toProduct
    let t := originalCoordinateHeight1104 e.chart C.toProduct
    IsOpen K ∧ K ⊆ e.chart.target ∧ MapsTo Q K K ∧
      (∀ z ∈ K, ContDiffAt ℝ ∞ Q z) ∧
      ∀ z ∈ K, ∀ v : V, metricSquare g (Q z) (fderiv ℝ Q z v) + (fderiv ℝ t z v)^2 =
        metricSquare g z v := by
  dsimp only
  let c := e.chart
  let Φ := C.toProduct
  let K := c '' R
  let g := nativeChartMatrix I G c
  let Q := originalCoordinatePrZero1104 c Φ
  let t := originalCoordinateHeight1104 c Φ
  let b := fun z : V => (Φ (c.symm z)).1
  let base := fun y : M => (Φ y).1
  let height := fun y : M => (Φ y).2
  have oK : IsOpen K := c.isOpen_image_of_subset_source oR re
  have mo : K ⊆ c.target := by
    rintro _ ⟨q,hq,rfl⟩
    exact c.map_source (re hq)
  have invR (z : V) (hz : z ∈ K) : c.symm z ∈ R := by
    obtain ⟨q,hq,rfl⟩ := hz
    rw [c.left_inv (re hq)]
    exact hq
  have projectedR (z : V) (hz : z ∈ K) : prZero1102 Φ (c.symm z) ∈ R := st (invR z hz)
  have zm (q : B) : (q,(0:ℝ)) ∈ Φ.target := by
    change (q,(0:ℝ)) ∈ C.toProduct.target
    rw [C.target_eq]
    change |(0:ℝ)| < C.radius
    simpa only [abs_zero] using C.radius_pos
  have qm : MapsTo Q K K := fun z hz => ⟨_,projectedR z hz,rfl⟩
  have ee (z : V) (hz : z ∈ K) : ContMDiffAt Iv I ∞ c.symm z :=
    (e.inverse z (mo hz)).contMDiffAt (c.open_target.mem_nhds (mo hz))
  have fΦ (y : M) (hy : y ∈ Φ.source) : ContMDiffAt I (ModelWithCorners.prod J Ir) ∞ Φ y :=
    (C.smooth y hy).contMDiffAt (Φ.open_source.mem_nhds hy)
  have ys (y : M) (hy : y ∈ Φ.source) : ContMDiffAt I J ∞ base y :=
    contMDiff_fst.contMDiffAt.comp y (fΦ y hy)
  have ts (y : M) (hy : y ∈ Φ.source) : ContMDiffAt I Ir ∞ height y :=
    contMDiff_snd.contMDiffAt.comp y (fΦ y hy)
  have bs (z : V) (hz : z ∈ K) : ContMDiffAt Iv J ∞ b z :=
    (ys _ (rΦ (invR z hz))).comp z (ee z hz)
  have tS (z : V) (hz : z ∈ K) : ContMDiffAt Iv Ir ∞ t z :=
    (ts _ (rΦ (invR z hz))).comp z (ee z hz)
  have qs (z : V) (hz : z ∈ K) : ContMDiffAt Iv Iv ∞ Q z := by
    let k := fun w : B × ℝ => (w.1,(0:ℝ))
    have hk : ContMDiff (ModelWithCorners.prod J Ir) (ModelWithCorners.prod J Ir) ∞ k :=
      contMDiff_fst.prodMk contMDiff_const
    have f := (fΦ _ (rΦ (invR z hz))).comp z (ee z hz)
    have fk := hk.contMDiffAt.comp z f
    have hi := (C.smooth_inv _ (zm (b z))).contMDiffAt (Φ.open_target.mem_nhds (zm (b z)))
    have hj := hi.comp z fk
    have h := re (projectedR z hz)
    exact ((e.smooth _ h).contMDiffAt (c.open_source.mem_nhds h)).comp z hj
  have factor (z : V) (hz : z ∈ K) (v : V) :
      metricSquare g z v =
        hB (b z) (mfderiv Iv J b z v) (mfderiv Iv J b z v) + (fderiv ℝ t z v)^2 := by
    have hMD := (ee z hz).mdifferentiableAt (by simp)
    have hb := mfderiv_comp z ((ys _ (rΦ (invR z hz))).mdifferentiableAt (by simp)) hMD
    have ht := mfderiv_comp z ((ts _ (rΦ (invR z hz))).mdifferentiableAt (by simp)) hMD
    change mfderiv Iv J b z = _ at hb
    change mfderiv Iv Ir t z = _ at ht
    rw [mfderiv_eq_fderiv] at ht
    let Vz := (genericSignedCollarTangentProduct I J Φ (c.symm z)) (mfderiv Iv I c.symm z v)
    have vb : Vz.1 = mfderiv Iv J b z v :=
      (congrArg (fun A : TangentSpace Iv z →L[ℝ] TangentSpace J (b z) => A v) hb).symm
    have vt : Vz.2 = fderiv ℝ t z v :=
      (congrArg (fun A : V →L[ℝ] ℝ => A v) ht).symm
    rw [originalNativeMetricSquare1104, pull _ (rΦ (invR z hz)),
      genericSignedCollarProductPullback_apply]
    change hB (b z) Vz.1 Vz.1 + Vz.2 * Vz.2 =
      hB (b z) (mfderiv Iv J b z v) (mfderiv Iv J b z v) + (fderiv ℝ t z v)^2
    rw [vb,vt,pow_two]
  have read (z : V) (hz : z ∈ K) : Φ (c.symm (Q z)) = (b z,0) := by
    change Φ (c.symm (c (prZero1102 Φ (c.symm z)))) = (b z,0)
    rw [c.left_inv (re (projectedR z hz))]
    exact Φ.right_inv (zm (b z))
  refine ⟨oK,mo,qm,fun z hz => contMDiffAt_iff_contDiffAt.mp (qs z hz),?_⟩
  intro z hz v
  have hbGerm : (b ∘ Q) =ᶠ[𝓝 z] b := by
    filter_upwards [oK.mem_nhds hz] with y hy
    have e₁ := congrArg Prod.fst (read y hy)
    exact e₁
  have htGerm : (t ∘ Q) =ᶠ[𝓝 z] (fun _ => (0:ℝ)) := by
    filter_upwards [oK.mem_nhds hz] with y hy
    exact congrArg Prod.snd (read y hy)
  have hDQ := (qs z hz).mdifferentiableAt (by simp)
  have hb := mfderiv_comp z ((bs _ (qm hz)).mdifferentiableAt (by simp)) hDQ
  rw [hbGerm.mfderiv_eq,mfderiv_eq_fderiv] at hb
  have ht := mfderiv_comp z ((tS _ (qm hz)).mdifferentiableAt (by simp)) hDQ
  rw [htGerm.mfderiv_eq,mfderiv_const,mfderiv_eq_fderiv,mfderiv_eq_fderiv] at ht
  have bv : mfderiv Iv J b (Q z) (fderiv ℝ Q z v) = mfderiv Iv J b z v :=
    (congrArg (fun A : V →L[ℝ] F => A v) hb).symm
  have tv : fderiv ℝ t (Q z) (fderiv ℝ Q z v) = 0 :=
    (congrArg (fun A : V →L[ℝ] ℝ => A v) ht).symm
  have hp : b (Q z) = b z := by
    have e₁ := congrArg Prod.fst (read z hz)
    exact e₁
  let horizontal (p : B) (w : F) : ℝ := hB p w w
  let b₁ : F := mfderiv Iv J b (Q z) (fderiv ℝ Q z v)
  let b₀ : F := mfderiv Iv J b z v
  let t₁ : ℝ := fderiv ℝ t (Q z) (fderiv ℝ Q z v)
  let t₀ : ℝ := fderiv ℝ t z v
  have hb₁ : b₁ = b₀ := bv
  have ht₁ : t₁ = 0 := tv
  change metricSquare g (Q z) (fderiv ℝ Q z v) + (fderiv ℝ t z v)^2 = metricSquare g z v
  rw [factor _ (qm hz),factor _ hz]
  change horizontal (b (Q z)) b₁ + t₁^2 + t₀^2 = horizontal (b z) b₀ + t₀^2
  rw [hp,hb₁,ht₁]
  simp

#print axioms originalNativeMetricSquare1104
#print axioms originalCollarCoordinateMetric1104
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC12
