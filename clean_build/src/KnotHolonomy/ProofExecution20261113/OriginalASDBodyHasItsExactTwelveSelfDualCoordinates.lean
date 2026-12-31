import KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalHodgeCoefficients
import KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference
import KnotHolonomy.ProofExecution20261113.OriginalASDFrozenOrdinaryBodyShowsItsNativeCoordinateRows
import KnotHolonomy.ProofExecution20261113.OriginalASDActualPeriodicBodyHighGraphHasBothCompactCutoffCommutators

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDBodyHasItsExactTwelveSelfDualCoordinates

universe u

open scoped Matrix MatrixOrder
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false

open private wedgeCoeff unitVec preferredOrientationSign native_hodge_on_metricFrame wedge_value from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference
open private alternating_pair_expansion pairSign from
  KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalHodgeCoefficients
open private axis from
  KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedOrdinaryChartHasItsActualMetricAndFirstConnectionCoefficients
open private ordinaryAffineLocalDiffeo from
  KnotHolonomy.ProofExecution20261113.OriginalASDRegularEndPatchReadsItsActualPerturbationAndGainsOrder
open private hodgeInAxes from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenOrdinaryBodyShowsItsNativeCoordinateRows

private abbrev M4 := Matrix (Fin 4) (Fin 4) ℝ
private abbrev M6 := Matrix (Fin 6) (Fin 6) ℝ
private abbrev M3 := Matrix (Fin 3) (Fin 3) ℝ
private abbrev low (i : Fin 3) : Fin 6 := Fin.castAdd 3 i
private abbrev high (i : Fin 3) : Fin 6 := Fin.natAdd 3 i
private abbrev H := FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient
private abbrev block (M : M6) : M3 := fun i j => M (low i) (high j)
private abbrev first (M : M6) : M3 := fun i j => M (low i) (low j)

private theorem color_finrank : Module.finrank ℝ ASDAdjoint.AdjointModel = 3 := by
  rw [AdjointModelIdentification.modelIdentification.val.toLinearEquiv.finrank_eq]
  rw [(WithLp.linearEquiv 2 ℝ (ℝ × ℂ)).finrank_eq]
  simp [Module.finrank_prod, Complex.finrank_real_complex]

private theorem contDiff_det {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {s : Set X}
    {A : X → Matrix ι ι ℝ} (h : ∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) s) :
    ContDiffOn ℝ ∞ (fun x => (A x).det) s := by
  simp only [Matrix.det_apply']
  exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul
    (contDiffOn_prod fun i _ => h (σ i) i)

private theorem contDiff_inverse_entry {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {s : Set X}
    {A : X → Matrix ι ι ℝ} (h : ∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) s)
    (hdet : ∀ x ∈ s, (A x).det ≠ 0) (i j : ι) :
    ContDiffOn ℝ ∞ (fun x => (A x)⁻¹ i j) s := by
  have hadj : ContDiffOn ℝ ∞ (fun x => (A x).adjugate i j) s := by
    simp only [Matrix.adjugate_apply]
    refine contDiff_det (fun a b => ?_)
    by_cases hab : a = j
    · simpa [Matrix.updateRow_apply, hab] using
        (contDiffOn_const (c := (Pi.single i 1 : ι → ℝ) b) (s := s))
    · simpa [Matrix.updateRow_apply, hab] using h a b
  apply (((contDiff_det h).inv hdet).mul hadj).congr
  intro x _
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  rfl

private theorem hodge_entries_smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {s : Set X} {A : X → M4} (h : ∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) s)
    (hpos : ∀ x ∈ s, Matrix.PosDef (A x)) (i j : Fin 6) :
    ContDiffOn ℝ ∞ (fun x => H (A x) i j) s := by
  simp only [FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient_exact.1]
  have hs : ContDiffOn ℝ ∞ (fun x => Real.sqrt (A x).det) s := by
    intro x hx
    exact ((contDiff_det h) x hx).sqrt (hpos x hx).det_pos.ne'
  have hi := contDiff_inverse_entry h (fun x hx => (hpos x hx).det_pos.ne')
  exact hs.mul (ContDiffOn.sum fun k _ => ContDiffOn.sum fun l _ =>
    ((hi _ k).mul (hi _ l)).mul contDiffOn_const)

private theorem cross_block_near_one :
    ∃ ε > (0 : ℝ), ∀ A : M4, ‖A - 1‖ < ε → (block (H A)).det ≠ 0 := by
  have hblock : block (H (1 : M4)) = 1 := by
    ext i j
    change H 1 (low i) (high j) = (1 : M3) i j
    calc
      _ = (if high j = ASDGeometry.complementaryPair (low i) then 1 else 0) :=
        FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient_exact.2.1 (low i) (high j)
      _ = _ := by
        fin_cases i <;> fin_cases j <;>
          norm_num [low, high, ASDGeometry.complementaryPair, Matrix.one_apply]
  have hdet : Continuous (fun M : M6 => (block M).det) := by
    apply continuousOn_univ.mp
    apply (contDiff_det (A := block) ?_).continuousOn
    intro i j
    have hId : ContDiffOn ℝ ∞ (fun M : M6 => M) univ := contDiffOn_id
    exact contDiffOn_pi.1 (contDiffOn_pi.1 hId (low i)) (high j)
  have hc : ContinuousAt (fun A : M4 => (block (H A)).det) 1 :=
    hdet.continuousAt.comp FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient_exact.2.2
  have hn : ∀ᶠ A : M4 in 𝓝 1, (block (H A)).det ≠ 0 :=
    hc.eventually_ne (by rw [hblock, Matrix.det_one]; norm_num)
  obtain ⟨ε, he, hε⟩ := Metric.mem_nhds_iff.mp hn
  exact ⟨ε, he, fun A hA => hε (by simpa [Metric.mem_ball, dist_eq_norm] using hA)⟩

/-- The actual signed Hodge operator squares to identity in the native metric frame. -/
private theorem native_hodge_twice {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (g : ASDGeometry.Metric G) (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ T : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ,
      ASDGeometry.hodgeAt G g q (ASDGeometry.hodgeAt G g q T) = T := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro T
  let e := CovariantSobolev.metricFrame g q
  let pair := fun k : Fin 6 => ![e (ASDGeometry.pairFirst k), e (ASDGeometry.pairSecond k)]
  let s := preferredOrientationSign G q
  let star := ASDGeometry.hodgeAt G g q (F := ℝ)
  have hco (l k : Fin 6) :
      wedgeCoeff (unitVec (ASDGeometry.pairFirst l)) (unitVec (ASDGeometry.pairSecond l)) k =
        if k = l then 1 else 0 := by
    fin_cases l <;> fin_cases k <;>
      norm_num [wedgeCoeff, unitVec, ASDGeometry.pairFirst, ASDGeometry.pairSecond]
  have hstar (A : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ) (l : Fin 6) :
      star A (pair l) = s • A (pair (ASDGeometry.complementaryPair l)) := by
    have h := native_hodge_on_metricFrame G g q A (ASDGeometry.pairFirst l)
      (ASDGeometry.pairSecond l)
    change star A (pair l) = s •
      (∑ k : Fin 6, wedgeCoeff (unitVec (ASDGeometry.pairFirst l))
        (unitVec (ASDGeometry.pairSecond l)) k • A (pair (ASDGeometry.complementaryPair k))) at h
    simpa only [hco, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using h
  have hpair (l : Fin 6) : star (star T) (pair l) = T (pair l) := by
    have hc : ASDGeometry.complementaryPair (ASDGeometry.complementaryPair l) = l := by
      fin_cases l <;> decide
    rw [hstar, hstar, hc, smul_smul]
    have hs : s * s = 1 := by
      dsimp [s, preferredOrientationSign]
      split <;> norm_num
    rw [hs, one_smul]
  have hb (i j : Fin 4) : star (star T) ![e i,e j] = T ![e i,e j] := by
    rw [alternating_pair_expansion (star (star T)) e i j, alternating_pair_expansion T e i j]
    exact Finset.sum_congr rfl fun k _ => congrArg (fun r : ℝ => pairSign i j k • r) (hpair k)
  let bas : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) q) :=
    (CFCMetricReadout.originalMetricONB g q).toBasis.map
      (PhysicalTangentMetric.PhysicalTangent.toNative g q)
  have hbas (i : Fin 4) : bas i = e i := by
    simp [bas, e, CFCMetricReadout.originalMetricONB_full_value]
  apply ContinuousAlternatingMap.toContinuousMultilinearMap_injective
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ : Fin 2 => bas)
  intro a
  have ha : (fun j : Fin 2 => bas (a j)) = ![e (a 0), e (a 1)] := by
    funext j
    fin_cases j <;> exact hbas _
  simp only [ha]
  exact hb (a 0) (a 1)

/-- Every six-vector is the readout of a physical alternating form in the actual affine axes. -/
private theorem affine_hodge_involution {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (g : ASDGeometry.Metric G) (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ e : Model 4 ≃L[ℝ] TangentSpace (𝓡 4) q,
      let v := fun i : Fin 4 => e (axis i)
      let M : M4 := fun i j => (ASDGeometry.tangentCoordinates G q (v j)).ofLp i
      let A : M4 := fun i j => g.tensor q (v i) (v j)
      Matrix.PosDef A →
      ASDGeometry.volumeCoefficient G g q * M.det = Real.sqrt A.det →
      H A * H A = (1 : M6) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro e v M A hA hOrient
  let T2 := TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ
  let pair := fun l : Fin 6 => ![v (ASDGeometry.pairFirst l),v (ASDGeometry.pairSecond l)]
  let read := fun (T : T2) (l : Fin 6) => T (pair l)
  let c : Fin 4 → TangentSpace (𝓡 4) q →L[ℝ] ℝ :=
    fun i => (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) i).comp e.symm.toContinuousLinearMap
  have hc (i j : Fin 4) : c i (v j) = if i = j then 1 else 0 := by
    change (e.symm (e (axis j))).ofLp i = _
    rw [e.symm_apply_apply]
    simp [axis, PiLp.single_apply]
  let wedge (k : Fin 6) : T2 :=
    realCovectorWedge (c (ASDGeometry.pairFirst k)) (c (ASDGeometry.pairSecond k))
  have hw (j k : Fin 6) : read (wedge k) j = if j = k then 1 else 0 := by
    change realCovectorWedge (c (ASDGeometry.pairFirst k)) (c (ASDGeometry.pairSecond k))
      ![v (ASDGeometry.pairFirst j), v (ASDGeometry.pairSecond j)] = _
    rw [wedge_value]
    simp only [hc]
    fin_cases j <;> fin_cases k <;> norm_num [ASDGeometry.pairFirst, ASDGeometry.pairSecond]
  have hsurj : Surjective read := by
    intro z
    refine ⟨∑ k : Fin 6, z k • wedge k, ?_⟩
    funext j
    change (∑ k : Fin 6, z k • wedge k) (pair j) = z j
    calc
      _ = ∑ k : Fin 6, (z k • wedge k) (pair j) :=
        ContinuousAlternatingMap.sum_apply (fun k : Fin 6 => z k • wedge k) (pair j)
      _ = ∑ k : Fin 6, z k * read (wedge k) j := rfl
      _ = _ := by simp [hw, mul_ite]
  have hread (T : T2) : read (ASDGeometry.hodgeAt G g q T) = H A *ᵥ read T := by
    funext l
    exact hodgeInAxes G g q e T hA hOrient l
  apply Matrix.ext_of_mulVec_single
  intro j
  obtain ⟨T,hT⟩ := hsurj (Pi.single j 1)
  rw [← hT, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, ← hread, ← hread, native_hodge_twice]

private def joinSix (z w : Fin 3 → ℝ) : Fin 6 → ℝ := Fin.append z w

private theorem join_low (z w : Fin 3 → ℝ) (i : Fin 3) : joinSix z w (low i) = z i :=
  Fin.append_left z w i

private theorem join_high (z w : Fin 3 → ℝ) (i : Fin 3) : joinSix z w (high i) = w i :=
  Fin.append_right z w i

private theorem low_mul (M : M6) (v : Fin 6 → ℝ) (i : Fin 3) :
    (M *ᵥ v) (low i) = (first M *ᵥ fun j => v (low j)) i +
      (block M *ᵥ fun j => v (high j)) i := by
  change (∑ j : Fin (3 + 3), M (low i) j * v j) = _
  exact Fin.sum_univ_add _

private theorem cross_block_apply {M : M6} (h : (block M).det ≠ 0) :
    Function.Injective (fun v : Fin 3 → ℝ => block M *ᵥ v) :=
  Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det (block M)).mpr (isUnit_iff_ne_zero.mpr h))

private theorem zero_of_low_zero {M : M6} (h : (block M).det ≠ 0) {v : Fin 6 → ℝ}
    (hv : ∀ i, v (low i) = 0) (hMv : ∀ i, (M *ᵥ v) (low i) = 0) : v = 0 := by
  have h0 : (fun i : Fin 3 => v (high i)) = 0 := by
    apply cross_block_apply h
    funext i
    have hv0 : (fun i => v (low i)) = 0 := funext hv
    have hm := low_mul M v i
    rw [hv0, Matrix.mulVec_zero, hMv i, Pi.zero_apply, zero_add] at hm
    simpa using hm.symm
  funext i
  refine Fin.addCases (m := 3) (n := 3) (fun j => ?_) (fun j => ?_) i
  · exact hv _
  · exact congrFun h0 _

private def restorationMatrix (M : M6) : M3 := (block M)⁻¹ * (1 - first M)

private theorem restore_vector_fixed {M : M6} (hM : M * M = 1) (h : (block M).det ≠ 0)
    (z : Fin 3 → ℝ) :
    M *ᵥ joinSix z (restorationMatrix M *ᵥ z) = joinSix z (restorationMatrix M *ᵥ z) := by
  let v := joinSix z (restorationMatrix M *ᵥ z)
  have hB : block M * restorationMatrix M = 1 - first M := by
    rw [restorationMatrix, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),
      Matrix.one_mul]
  have hlow (i : Fin 3) : (M *ᵥ v) (low i) = v (low i) := by
    rw [low_mul]
    have hv1 : (fun j => v (low j)) = z := funext (join_low _ _)
    have hv2 : (fun j => v (high j)) = restorationMatrix M *ᵥ z := funext (join_high _ _)
    rw [hv1, hv2, Matrix.mulVec_mulVec, hB, Matrix.sub_mulVec, Matrix.one_mulVec]
    rw [show v (low i) = z i from join_low _ _ _]
    change (first M *ᵥ z) i + (z i - (first M *ᵥ z) i) = z i
    ring
  let r := M *ᵥ v - v
  have hr (i : Fin 3) : r (low i) = 0 := sub_eq_zero.mpr (hlow i)
  have hm : M *ᵥ r = -r := by
    rw [show r = M *ᵥ v - v by rfl, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hM, Matrix.one_mulVec,
      neg_sub]
  exact sub_eq_zero.mp (zero_of_low_zero h hr (fun i => by rw [hm]; simp [hr i]))

private theorem fixed_vector_unique {M : M6} (h : (block M).det ≠ 0)
    {v w : Fin 6 → ℝ} (hv : M *ᵥ v = v) (hw : M *ᵥ w = w)
    (hvw : ∀ i, v (low i) = w (low i)) : v = w := by
  apply sub_eq_zero.mp
  refine zero_of_low_zero h (fun i => sub_eq_zero.mpr (hvw i)) (fun i => ?_)
  rw [Matrix.mulVec_sub, hv, hw]
  exact sub_eq_zero.mpr (hvw i)

private abbrev C12 := EuclideanSpace ℝ (Fin 3 × Fin 4)
private abbrev F0 := EuclideanSpace ℝ (Fin 3)
private abbrev F6 := EuclideanSpace ℝ (Fin 3 × Fin 6)
private abbrev Full := WithLp 2 (F0 × F6)

private def euclideanCLM {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ι : Type*} [Fintype ι] (f : ι → X →L[ℝ] ℝ) : X →L[ℝ] EuclideanSpace ℝ ι :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi f)

private def scalarProjection (i : Fin 3) : Full →L[ℝ] ℝ :=
  (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i).comp (WithLp.fstL 2 ℝ F0 F6)

private def formProjection (i : Fin 3) (l : Fin 6) : Full →L[ℝ] ℝ :=
  (PiLp.proj 2 (fun _ : Fin 3 × Fin 6 => ℝ) (i,l)).comp (WithLp.sndL 2 ℝ F0 F6)

private def bodyEncode : Full →L[ℝ] C12 :=
  euclideanCLM fun p => Fin.cases (scalarProjection p.1)
    (fun j => (2 : ℝ) • formProjection p.1 (low j)) p.2

private theorem encode_coordinate (y : Full) (i : Fin 3) (r : Fin 4) :
    (bodyEncode y).ofLp (i,r) = Fin.cases (y.ofLp.1.ofLp i)
      (fun j => 2 * y.ofLp.2.ofLp (i,low j)) r := by
  refine Fin.cases ?_ (fun j => ?_) r
  · rfl
  · rfl

private def inputCoordinate (i : Fin 3) (r : Fin 4) : C12 →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 3 × Fin 4 => ℝ) (i,r)

private def halfCoordinate (i j : Fin 3) : C12 →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • inputCoordinate i j.succ

private def restoreBase : C12 →L[ℝ] Full :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ F0 F6).symm.toContinuousLinearMap.comp
    ((euclideanCLM fun i => inputCoordinate i 0).prod
      (euclideanCLM fun p => Fin.append (halfCoordinate p.1) (fun _ : Fin 3 => 0) p.2))

private def restoreBasis (i j k : Fin 3) : C12 →L[ℝ] Full :=
  (halfCoordinate i k).smulRight (WithLp.toLp 2 (0, EuclideanSpace.single (i,high j) 1))

private def restoreRows (R : M3) : C12 →L[ℝ] Full :=
  restoreBase + ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, R j k • restoreBasis i j k

private theorem restore_scalar (R : M3) (a : C12) (i : Fin 3) :
    (restoreRows R a).ofLp.1.ofLp i = a.ofLp (i,0) := by
  change scalarProjection i (restoreRows R a) = _
  simp only [restoreRows, add_apply, map_add, sum_apply,
    map_sum, smul_apply, map_smul]
  have hbase : scalarProjection i (restoreBase a) = a.ofLp (i,0) := rfl
  have hb (c j k : Fin 3) : scalarProjection i (restoreBasis c j k a) = 0 := by
    change ((halfCoordinate c k a) • (0 : F0)).ofLp i = 0
    rw [smul_zero]
    rfl
  simp [hbase, hb]

private theorem restore_form (R : M3) (a : C12) (i : Fin 3) :
    (fun l : Fin 6 => (restoreRows R a).ofLp.2.ofLp (i,l)) =
      joinSix (fun j => halfCoordinate i j a) (R *ᵥ fun j => halfCoordinate i j a) := by
  have hbase (l : Fin 6) : formProjection i l (restoreBase a) =
      joinSix (fun j => halfCoordinate i j a) 0 l := by
    change Fin.append (halfCoordinate i) (fun _ : Fin 3 => 0) l a = _
    refine Fin.addCases (m := 3) (n := 3) (fun j => ?_) (fun j => ?_) l
    · rw [Fin.append_left, join_low]
    · rw [Fin.append_right, join_high]
      rfl
  have hb (l : Fin 6) (c j k : Fin 3) :
      formProjection i l (restoreBasis c j k a) =
        if c = i ∧ high j = l then halfCoordinate c k a else 0 := by
    change ((halfCoordinate c k a) • EuclideanSpace.single (c,high j) (1 : ℝ)).ofLp (i,l) = _
    simp only [PiLp.smul_apply, PiLp.single_apply, Prod.mk.injEq, smul_eq_mul, mul_ite,
      mul_one, mul_zero, eq_comm]
  funext l
  change formProjection i l (restoreRows R a) = _
  simp only [restoreRows, add_apply, map_add, sum_apply,
    map_sum, smul_apply, map_smul, hbase, hb, smul_eq_mul]
  let correction (l : Fin 6) :=
    ∑ c : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      R j k * (if c = i ∧ high j = l then halfCoordinate c k a else 0)
  change joinSix (fun j => halfCoordinate i j a) 0 l + correction l = _
  refine Fin.addCases (m := 3) (n := 3) (fun j => ?_) (fun j => ?_) l
  · change joinSix (fun k => halfCoordinate i k a) 0 (low j) + correction (low j) =
      joinSix (fun k => halfCoordinate i k a) (R *ᵥ fun k => halfCoordinate i k a) (low j)
    rw [join_low, join_low]
    have hne (j' : Fin 3) : high j' ≠ low j := by
      intro h
      have hh := congrArg Fin.val h
      change 3 + j'.val = j.val at hh
      have hj := j.isLt
      omega
    have hz : correction (low j) = 0 := by
      simp only [correction, hne, and_false, ite_false, mul_zero, Finset.sum_const_zero]
    rw [hz, add_zero]
  · change joinSix (fun k => halfCoordinate i k a) 0 (high j) + correction (high j) =
      joinSix (fun k => halfCoordinate i k a) (R *ᵥ fun k => halfCoordinate i k a) (high j)
    rw [join_high, join_high, Pi.zero_apply, zero_add]
    let term (c j' k : Fin 3) :=
      R j' k * (if c = i ∧ high j' = high j then halfCoordinate c k a else 0)
    calc
      correction (high j) = ∑ j' : Fin 3, ∑ k : Fin 3, term i j' k := by
        change (∑ c : Fin 3, ∑ j' : Fin 3, ∑ k : Fin 3, term c j' k) = _
        apply Finset.sum_eq_single i
        · intro c _ hc
          simp only [term, hc, false_and, ite_false, mul_zero, Finset.sum_const_zero]
        · intro hc
          exact (hc (Finset.mem_univ _)).elim
      _ = ∑ k : Fin 3, term i j k := by
        apply Finset.sum_eq_single j
        · intro j' _ hj
          have hn : high j' ≠ high j := (Fin.natAdd_injective 3 3).ne hj
          simp only [term, hn, and_false, ite_false, mul_zero, Finset.sum_const_zero]
        · intro hj
          exact (hj (Finset.mem_univ _)).elim
      _ = _ := by simp only [term, Matrix.mulVec, dotProduct, true_and, ite_true]

private theorem smooth_restore_rows {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {s : Set X} {M : X → M6} (h : ∀ i j, ContDiffOn ℝ ∞ (fun x => M x i j) s)
    (hdet : ∀ x ∈ s, (block (M x)).det ≠ 0) :
    ContDiffOn ℝ ∞ (fun x => restoreRows (restorationMatrix (M x))) s := by
  have hi := contDiff_inverse_entry (A := fun x => block (M x))
    (fun i j => h (low i) (high j)) hdet
  have hr (i j : Fin 3) :
      ContDiffOn ℝ ∞ (fun x => restorationMatrix (M x) i j) s := by
    simp only [restorationMatrix, Matrix.mul_apply, Matrix.sub_apply]
    exact ContDiffOn.sum fun k _ => (hi i k).mul (contDiffOn_const.sub (h (low k) (low j)))
  exact contDiffOn_const.add (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
    ContDiffOn.sum fun k _ => (hr j k).smul contDiffOn_const)

private theorem half_input (a : C12) (i j : Fin 3) : halfCoordinate i j a = a.ofLp (i,j.succ) / 2 := by
  change (1 / 2 : ℝ) * a.ofLp (i,j.succ) = a.ofLp (i,j.succ) / 2
  ring

private theorem full_ext {y y' : Full}
    (h0 : ∀ i, y.ofLp.1.ofLp i = y'.ofLp.1.ofLp i)
    (h6 : ∀ i j, y.ofLp.2.ofLp (i,j) = y'.ofLp.2.ofLp (i,j)) : y = y' := by
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ F0 F6).injective
  apply Prod.ext
  · exact PiLp.ext h0
  · exact PiLp.ext (fun ij => h6 ij.1 ij.2)

private theorem project_selfdual_vector {M : M6} (hM : M * M = 1) (v : Fin 6 → ℝ) :
    M *ᵥ ((1 / 2 : ℝ) • (v + M *ᵥ v)) = (1 / 2 : ℝ) • (v + M *ᵥ v) := by
  rw [Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_mulVec, hM, Matrix.one_mulVec,
    add_comm v]

set_option linter.unusedVariables false in
theorem the_same_actual_body_selfdual_target_is_encoded_by_the_twelve_periodic_coordinates :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Dref := S.nativeAdjoint;
  let _μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  let V := Model 4;
  let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let C := EuclideanSpace ℝ (Fin 3 × Fin 4);
  let F0 := EuclideanSpace ℝ (Fin 3);
  let F6 := EuclideanSpace ℝ (Fin 3 × Fin 6);
  let Y := WithLp 2 (F0 × F6);
  let T0 := ASDAdjoint.CovariantTensor E 0;
  let Form := ASDClosedGraph.TwoForm E;
  let b := stdOrthonormalBasis ℝ ad;
  let G4 := Matrix (Fin 4) (Fin 4) ℝ;
  let low := fun i : Fin 3 => (Fin.castLE (by decide : 3 ≤ 6) i : Fin 6);
  let high := fun i : Fin 3 => (Fin.natAdd 3 i : Fin 6);
  let H := FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient;
  ∃ (hcolor : Module.finrank ℝ ad = 3) (ε : ℝ), 0 < ε ∧
    (∀ Gm : G4, ‖Gm - (1 : G4)‖ < ε →
      Matrix.det (fun i j : Fin 3 => H Gm (low i) (high j)) ≠ 0) ∧
    ∀ (a₀ : P) (L : V ≃L[ℝ] V) (Uhat O : Set V),
      let c := extChartAt (𝓡 4) a₀;
      let coord := fun x : V => c a₀ + L x;
      let qMap := fun x : V => c.symm (coord x);
      let U := coord ⁻¹' (AdjointTensorChartReadout.chartDomain E J a₀);
      let fiber := fun x : V =>
        (trivializationAt ad (ASDAdjoint.Fiber E) a₀).continuousLinearMapAt ℝ (qMap x);
      let dir := fun (x : V) (i : Fin 4) => mfderiv (𝓘(ℝ, V)) (𝓡 4) qMap x (d i);
      let gram : V → G4 := fun x => fun i j => g.tensor (qMap x) (dir x i) (dir x j);
      let frameMat : V → G4 := fun x => fun i j =>
        ((ASDGeometry.tangentCoordinates G (qMap x)) (dir x j)).ofLp i;
      IsOpen Uhat → Uhat ⊆ U → IsOpen O → IsCompact (closure O) → closure O ⊆ Uhat →
      (∀ x ∈ Uhat, ASDGeometry.volumeCoefficient G g (qMap x) * Matrix.det (frameMat x) =
        Real.sqrt (Matrix.det (gram x))) →
      (∀ x ∈ Uhat, ‖gram x - (1 : G4)‖ < ε) →
      let color := fun (x : V) (u : ASDAdjoint.Fiber E (qMap x)) (i : Fin 3) =>
        b.repr (fiber x u) (Fin.cast hcolor.symm i);
      let coeff := fun (T : Form) (x : V) =>
        (WithLp.toLp 2 (fun ci : Fin 3 × Fin 6 =>
          color x (T (qMap x) ![dir x (ASDGeometry.pairFirst ci.2),
            dir x (ASDGeometry.pairSecond ci.2)]) ci.1) : F6);
      let phys := fun (u : T0) (T : Form) (x : V) =>
        (WithLp.toLp 2
          ((WithLp.toLp 2 (fun ci : Fin 3 => color x (u (qMap x) 0) ci) : F0), coeff T x) : Y);
      let SD := fun (x : V) (y : Y) =>
        ∀ i : Fin 3, ∀ l : Fin 6,
          (∑ j : Fin 6, H (gram x) l j * (WithLp.ofLp y).2.ofLp (i,j)) =
            (WithLp.ofLp y).2.ofLp (i,l);
      (∀ x ∈ Uhat, Matrix.PosDef (gram x) ∧ H (gram x) * H (gram x) = (1 : Matrix (Fin 6) (Fin 6) ℝ)) ∧
      (∀ x ∈ Uhat, ∀ (u : T0) (T : Form), SD x (phys u (ASDClosedGraph.selfDualPart E g T) x)) ∧
      ∃ (encode : Y →L[ℝ] C) (restore : V → C →L[ℝ] Y),
        (∀ y i r, (encode y).ofLp (i,r) =
          Fin.cases ((WithLp.ofLp y).1.ofLp i)
            (fun j : Fin 3 => 2 * (WithLp.ofLp y).2.ofLp (i,low j)) r) ∧
        ContDiffOn ℝ ∞ restore Uhat ∧
        (∀ x ∈ Uhat, ∀ a : C, SD x (restore x a) ∧ encode (restore x a) = a) ∧
        (∀ x ∈ Uhat, ∀ y : Y, SD x y → restore x (encode y) = y) ∧
        (∃ D > (0 : ℝ), ∀ x ∈ closure O, ‖restore x‖ ≤ D) ∧
        ∀ x ∈ Uhat, ∀ (u : T0) (T : Form) (i : Fin 3) (j : Fin 3),
          (encode (phys u (ASDClosedGraph.selfDualPart E g T) x)).ofLp (i,j.succ) =
            (coeff T x).ofLp (i,low j) +
              ∑ k : Fin 6, H (gram x) (low j) k * (coeff T x).ofLp (i,k) := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  intro E J g _Dref _μ ad hGeo V d C Fz Fs Y T0 Form b G4 lo hi Hodge
  obtain ⟨ε,hε,hεgood⟩ := cross_block_near_one
  refine ⟨color_finrank, ε, hε, hεgood, ?_⟩
  intro a₀ L Uhat O c coord qMap U fiber dir gram frameMat hUhat hSub _hO hCompact hCU
    hOrient hNear color coeff phys SD
  have hGram : ContDiffOn ℝ ∞ gram Uhat ∧ (∀ x ∈ Uhat, Matrix.PosDef (gram x)) := by
    have hLocal (x : V) (hx : x ∈ Uhat) :
        ∃ U' : Set V, IsOpen U' ∧ x ∈ U' ∧ ContDiffOn ℝ ∞ gram U' ∧ Matrix.PosDef (gram x) := by
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUhat x hx
      let W := Metric.ball x (r / 2)
      have hW : IsOpen W := Metric.isOpen_ball
      have hWclosed : closure W ⊆ Metric.closedBall x (r / 2) :=
        closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
      have hWcompact : IsCompact (closure W) :=
        (isCompact_closedBall x (r / 2)).of_isClosed_subset isClosed_closure hWclosed
      have hWU : closure W ⊆ U := hWclosed.trans
        ((Metric.closedBall_subset_ball (half_lt_self hr)).trans (hball.trans hSub))
      obtain ⟨U', _gV, _B, _D, hU', hW', _, hs, hp, _⟩ :=
        OriginalASDNormalizedOrdinaryChartHasItsActualMetricAndFirstConnectionCoefficients.the_same_original_ordinary_chart_has_the_literal_smooth_metric_and_reference_coefficients
          S hGeo a₀ L W hW hWcompact hWU
      have hx' := hW' (subset_closure (Metric.mem_ball_self (half_pos hr) : x ∈ W))
      exact ⟨U', hU', hx', hs, hp x hx'⟩
    exact ⟨fun x hx => by
      obtain ⟨U', hU', hx', hs, _⟩ := hLocal x hx
      exact ((hs x hx').contDiffAt (hU'.mem_nhds hx')).contDiffWithinAt,
      fun x hx => (hLocal x hx).choose_spec.2.2.2⟩
  obtain ⟨raw, hRaw, hRawData⟩ := ordinaryAffineLocalDiffeo G a₀ L
  let part := raw.toPartialEquiv.copy qMap hRaw raw.symm rfl raw.source rfl raw.target rfl
  let chart := raw.replacePartialEquiv part (PartialEquiv.copy_eq _ _ _ _ _ _ _ _ _).symm
  have hChartEq : chart = raw := raw.replacePartialEquiv_eq_self _ _
  have hEqv (x : V) (hx : x ∈ Uhat) :
      ∃ e : V ≃L[ℝ] TangentSpace (𝓡 4) (qMap x), ∀ i : Fin 4, e (axis i) = dir x i := by
    have hChart :
        x ∈ chart.source ∧ ContMDiffAt (𝓡 4) (𝓡 4) ∞ chart x ∧
          ContMDiffAt (𝓡 4) (𝓡 4) ∞ chart.symm (chart x) := by
      rw [hChartEq]
      exact hRawData x (hSub hx).1
    obtain ⟨e,he⟩ := original_smooth_local_coordinate_mfderiv_invertible chart x
      hChart.1 hChart.2.1 hChart.2.2
    refine ⟨(NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.trans e, fun i => ?_⟩
    exact DFunLike.congr_fun he (d i)
  have hStar (x : V) (hx : x ∈ Uhat) :
      (∀ (T : (TangentSpace (𝓡 4) (qMap x) [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E (qMap x)))
          (l : Fin 6),
        ASDGeometry.hodgeAt G g (qMap x) T
          ![dir x (ASDGeometry.pairFirst l),dir x (ASDGeometry.pairSecond l)] =
          ∑ k : Fin 6, Hodge (gram x) l k •
            T ![dir x (ASDGeometry.pairFirst k),dir x (ASDGeometry.pairSecond k)]) ∧
        Hodge (gram x) * Hodge (gram x) = (1 : M6) := by
    obtain ⟨e,he⟩ := hEqv x hx
    let ge : M4 := fun i j => g.tensor (qMap x) (e (axis i)) (e (axis j))
    let me : M4 := fun i j => (ASDGeometry.tangentCoordinates G (qMap x) (e (axis j))).ofLp i
    have hg : ge = gram x := by
      ext i j
      change g.tensor (qMap x) (e (axis i)) (e (axis j)) = _
      rw [he, he]
    have hm : me = frameMat x := by
      ext i j
      change (ASDGeometry.tangentCoordinates G (qMap x) (e (axis j))).ofLp i = _
      rw [he]
    have hp : Matrix.PosDef ge := hg ▸ hGram.2 x hx
    have hor : ASDGeometry.volumeCoefficient G g (qMap x) * me.det = Real.sqrt ge.det := by
      rw [hm, hg]
      exact hOrient x hx
    constructor
    · intro T l
      have hh := hodgeInAxes G g (qMap x) e T hp hor l
      change ASDGeometry.hodgeAt G g (qMap x) T
          ![e (axis (ASDGeometry.pairFirst l)),e (axis (ASDGeometry.pairSecond l))] =
        ∑ k : Fin 6, H ge l k •
          T ![e (axis (ASDGeometry.pairFirst k)),e (axis (ASDGeometry.pairSecond k))] at hh
      simp only [hg, he] at hh
      exact hh
    · have hh := affine_hodge_involution G g (qMap x) e hp hor
      change H ge * H ge = (1 : M6) at hh
      rw [hg] at hh
      exact hh
  let cv := fun (T : Form) (x : V) (i : Fin 3) => fun l : Fin 6 => (coeff T x).ofLp (i,l)
  have hProject (x : V) (hx : x ∈ Uhat) (T : Form) (i : Fin 3) :
      cv (ASDClosedGraph.selfDualPart E g T) x i =
        (1 / 2 : ℝ) • (cv T x i + Hodge (gram x) *ᵥ cv T x i) := by
    let p : ASDAdjoint.Fiber E (qMap x) →L[ℝ] ℝ :=
      (PiLp.proj 2 (fun _ : Fin (Module.finrank ℝ ad) => ℝ) (Fin.cast color_finrank.symm i)).comp
        (b.repr.toContinuousLinearMap.comp (fiber x))
    have hp (v : ASDAdjoint.Fiber E (qMap x)) : p v = color x v i := rfl
    funext l
    let pair := fun k : Fin 6 => ![dir x (ASDGeometry.pairFirst k),dir x (ASDGeometry.pairSecond k)]
    change p ((1 / 2 : ℝ) • ((T (qMap x)) (pair l) +
      ASDGeometry.hodgeAt G g (qMap x) (T (qMap x)) (pair l))) =
      (1 / 2 : ℝ) * (p (T (qMap x) (pair l)) +
        ∑ k : Fin 6, Hodge (gram x) l k * p (T (qMap x) (pair k)))
    rw [map_smul, map_add]
    have hh := (hStar x hx).1 (T (qMap x)) l
    change ASDGeometry.hodgeAt G g (qMap x) (T (qMap x)) (pair l) =
      ∑ k : Fin 6, Hodge (gram x) l k • (T (qMap x)) (pair k) at hh
    rw [hh]
    simp only [map_sum, map_smul, smul_eq_mul]
  let r := fun x : V => restoreRows (restorationMatrix (Hodge (gram x)))
  have hDet (x : V) (hx : x ∈ Uhat) : (block (Hodge (gram x))).det ≠ 0 :=
    hεgood (gram x) (hNear x hx)
  have hSmooth : ContDiffOn ℝ ∞ r Uhat :=
    smooth_restore_rows
      (hodge_entries_smooth (fun i j => (contDiffOn_pi.1 (contDiffOn_pi.1 hGram.1 i) j)) hGram.2) hDet
  refine ⟨fun x hx => ⟨hGram.2 x hx, (hStar x hx).2⟩, ?_, bodyEncode, r,
    encode_coordinate, hSmooth, ?_, ?_, ?_, ?_⟩
  · intro x hx u T i l
    have h := project_selfdual_vector (hStar x hx).2 (cv T x i)
    rw [← hProject x hx T i] at h
    exact congrFun h l
  · intro x hx a
    have hForm (i : Fin 3) := restore_form (restorationMatrix (Hodge (gram x))) a i
    refine ⟨?_, ?_⟩
    · intro i l
      have h := restore_vector_fixed (hStar x hx).2 (hDet x hx) (fun j => halfCoordinate i j a)
      rw [← hForm i] at h
      exact congrFun h l
    · apply PiLp.ext
      intro ir
      rcases ir with ⟨i,rIndex⟩
      change (bodyEncode (r x a)).ofLp (i,rIndex) = a.ofLp (i,rIndex)
      refine Fin.cases ?_ (fun j => ?_) rIndex
      · rw [encode_coordinate]
        exact restore_scalar (restorationMatrix (Hodge (gram x))) a i
      · rw [encode_coordinate]
        change 2 * (r x a).ofLp.2.ofLp (i,low j) = _
        rw [congrFun (hForm i) (low j), join_low, half_input]
        ring
  · intro x hx y hy
    let a := bodyEncode y
    apply full_ext
    · intro i
      rw [restore_scalar, encode_coordinate]
      rfl
    · intro i l
      let w := fun k : Fin 6 => y.ofLp.2.ofLp (i,k)
      have hw : Hodge (gram x) *ᵥ w = w := funext (hy i)
      have hform := restore_form (restorationMatrix (Hodge (gram x))) a i
      have hRest := restore_vector_fixed (hStar x hx).2 (hDet x hx) (fun j => halfCoordinate i j a)
      have hEq := fixed_vector_unique (hDet x hx) hRest hw (fun j => by
        rw [join_low, half_input]
        change (bodyEncode y).ofLp (i,j.succ) / 2 = _
        rw [encode_coordinate]
        change (2 * w (lo j)) / 2 = w (lo j)
        ring)
      exact (congrFun hform l).trans (congrFun hEq l)
  · obtain ⟨D, hD⟩ := hCompact.exists_bound_of_continuousOn (hSmooth.continuousOn.mono hCU)
    refine ⟨max D 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x hx => ?_⟩
    exact (hD x hx).trans (le_max_left _ _)
  · intro x hx u T i j
    rw [encode_coordinate]
    change (2 : ℝ) * (cv (ASDClosedGraph.selfDualPart E g T) x i (lo j)) = _
    rw [hProject x hx T i]
    change (2 : ℝ) * ((1 / 2 : ℝ) *
      (cv T x i (lo j) + ∑ k : Fin 6, Hodge (gram x) (lo j) k * cv T x i k)) =
      cv T x i (lo j) + ∑ k : Fin 6, Hodge (gram x) (lo j) k * cv T x i k
    ring

end KnotHolonomy.ProofExecution20261113.OriginalASDBodyHasItsExactTwelveSelfDualCoordinates
