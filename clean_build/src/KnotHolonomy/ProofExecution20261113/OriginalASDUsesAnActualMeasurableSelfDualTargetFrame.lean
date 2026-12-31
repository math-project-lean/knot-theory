import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationNativeTargetDimension

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeTarget
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationNativeTargetDimension
open scoped _root_.Topology Manifold ContDiff InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option maxRecDepth 4096
set_option maxHeartbeats 12000000

open private preferredOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference

namespace KnotHolonomy.ProofExecution20261113.OriginalASDUsesAnActualMeasurableSelfDualTargetFrame
universe u

def ExpectedOriginalASDUsesAnActualMeasurableSelfDualTargetFrame : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel P
    let H := EuclideanSpace ℝ (Fin 12)
    let b := EuclideanSpace.basisFun (Fin 12) ℝ
    let sign := preferredOrientationSign G
    Measurable sign →
    ∃ frame : P → H →ₗᵢ[ℝ] NativeTargetValue,
      (∀ q, Set.range (frame q) = (nativeTargetValues S q : Set NativeTargetValue)) ∧
      (∀ q q', sign q = sign q' → frame q = frame q') ∧
      (∀ v : H, Measurable (fun q => frame q v)) ∧
      (∀ v : H, AEStronglyMeasurable (fun q => frame q v) S.measure) ∧
      let adj := fun q (w : NativeTargetValue) =>
        (WithLp.toLp 2 (fun i : Fin 12 => inner ℝ (frame q (b i)) w) : H)
      (∀ w : NativeTargetValue, Measurable (fun q => adj q w)) ∧
      (∀ q (v : H), adj q (frame q v) = v) ∧
      (∀ q (w : NativeTargetValue), w ∈ nativeTargetValues S q → frame q (adj q w) = w)


open scoped BigOperators
open KnotHolonomy.ProofExecution20261113.CFCMetricReadout
open KnotHolonomy.ProofExecution20261113.PhysicalTangentMetric.PhysicalTangent
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeOrientation
open KnotHolonomy.Dots.Development.ImmersedCobordism

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 60000

open private native_hodge_on_metricFrame wedge_value wedgeCoeff unitVec from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference
open private alternating_pair_expansion pairSign from
  KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalHodgeCoefficients
open private pair_unit_wedge from
  KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeOrientation
open private original_coefficient_dimension_eq_three from
  KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationNativeTargetDimension

private abbrev Color := Fin ASDDomains.coefficientDimension
private abbrev TargetColumn := Color ⊕ (Fin 3 × Color)
private abbrev H12 := EuclideanSpace ℝ (Fin 12)

private def low (i : Fin 3) : Fin 6 := Fin.castAdd 3 i
private def high (i : Fin 3) : Fin 6 := Fin.natAdd 3 i

private theorem low_injective : Function.Injective low := by decide
private theorem high_injective : Function.Injective high := by decide
private theorem low_ne_high (i j : Fin 3) : low i ≠ high j := by
  fin_cases i <;> fin_cases j <;> decide

private theorem complement_high (i : Fin 3) :
    ASDGeometry.complementaryPair (high i) = low i := by
  fin_cases i <;> decide

private theorem complementary_involutive (j : Fin 6) :
    ASDGeometry.complementaryPair (ASDGeometry.complementaryPair j) = j := by
  fin_cases j <;> decide

private theorem complement_eq_low_iff (l : Fin 6) (i : Fin 3) :
    ASDGeometry.complementaryPair l = low i ↔ l = high i := by
  constructor
  · intro h
    simpa only [complementary_involutive] using
      congrArg ASDGeometry.complementaryPair (h.trans (complement_high i).symm)
  · rintro rfl
    exact complement_high i

private def pairWord (j : Fin 6) (reverse : Bool) : Fin 2 → Fin 4 :=
  if reverse then ![ASDGeometry.pairSecond j, ASDGeometry.pairFirst j]
  else ![ASDGeometry.pairFirst j, ASDGeometry.pairSecond j]

private theorem pairWord_injective :
    Function.Injective (fun p : Fin 6 × Bool => pairWord p.1 p.2) := by decide

private theorem pairWord_eq_iff (j k : Fin 6) (reverse swap : Bool) :
    pairWord j reverse = pairWord k swap ↔ j = k ∧ reverse = swap := by
  constructor
  · intro h
    exact Prod.mk.inj (pairWord_injective h)
  · rintro ⟨rfl, rfl⟩
    rfl

private def wedgeColumn (l : Fin 6) (c : Color) : NativeTwoValue :=
  EuclideanSpace.single (pairWord l false, c) 1 -
    EuclideanSpace.single (pairWord l true, c) 1

private def signedColumn (s : ℝ) (i : Fin 3) (c : Color) : NativeTwoValue :=
  (1 / 2 : ℝ) • (wedgeColumn (low i) c + s • wedgeColumn (high i) c)

private def scalarColumn (c : Color) : NativeZeroValue :=
  EuclideanSpace.single ((fun j : Fin 0 => Fin.elim0 j), c) 1

private def targetColumn (s : ℝ) : TargetColumn → NativeTargetValue
  | .inl c => WithLp.toLp 2 (scalarColumn c, 0)
  | .inr (i, c) => WithLp.toLp 2 (0, signedColumn s i c)

private theorem inner_standard_columns {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    inner ℝ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j 1) =
      if i = j then 1 else 0 := by
  rw [← EuclideanSpace.basisFun_apply, ← EuclideanSpace.basisFun_apply]
  exact orthonormal_iff_ite.mp (EuclideanSpace.basisFun ι ℝ).orthonormal i j

private theorem inner_wedge_columns (j k : Fin 6) (c d : Color) :
    inner ℝ (wedgeColumn j c) (wedgeColumn k d) =
      if j = k ∧ c = d then 2 else 0 := by
  simp only [wedgeColumn, inner_sub_left, inner_sub_right, inner_standard_columns,
    Prod.mk.injEq, pairWord_eq_iff]
  by_cases h : j = k ∧ c = d
  · simp [h]
    norm_num
  · simp [h]

private theorem inner_signed_columns (s : ℝ) (hs : s * s = 1)
    (i j : Fin 3) (c d : Color) :
    inner ℝ (signedColumn s i c) (signedColumn s j d) =
      if (i, c) = (j, d) then 1 else 0 := by
  have hLL : inner ℝ (wedgeColumn (low i) c) (wedgeColumn (low j) d) =
      if i = j ∧ c = d then 2 else 0 := by
    simpa only [low_injective.eq_iff] using inner_wedge_columns (low i) (low j) c d
  have hHH : inner ℝ (wedgeColumn (high i) c) (wedgeColumn (high j) d) =
      if i = j ∧ c = d then 2 else 0 := by
    simpa only [high_injective.eq_iff] using inner_wedge_columns (high i) (high j) c d
  have hLH : inner ℝ (wedgeColumn (low i) c) (wedgeColumn (high j) d) = 0 := by
    simp only [inner_wedge_columns, low_ne_high, false_and, ite_false]
  have hHL : inner ℝ (wedgeColumn (high i) c) (wedgeColumn (low j) d) = 0 := by
    have ne : high i ≠ low j := (low_ne_high j i).symm
    simp only [inner_wedge_columns, ne, false_and, ite_false]
  simp only [signedColumn, real_inner_smul_left, real_inner_smul_right, inner_add_left,
    inner_add_right, hLL, hHH, hLH, hHL, Prod.mk.injEq]
  by_cases h : i = j ∧ c = d
  · simp [h]
    calc
      _ = (1 + s * s) / 2 := by ring
      _ = 1 := by rw [hs]; norm_num
  · simp only [h, ite_false, mul_zero, add_zero]

private theorem target_columns_orthonormal (s : ℝ) (hs : s * s = 1) :
    Orthonormal ℝ (targetColumn s) := by
  rw [orthonormal_iff_ite]
  intro i j
  rcases i with c | ⟨i, c⟩ <;> rcases j with d | ⟨j, d⟩
  · change inner ℝ (scalarColumn c) (scalarColumn d) + inner ℝ (0 : NativeTwoValue) 0 = _
    rw [inner_zero_left, add_zero]
    unfold scalarColumn
    rw [inner_standard_columns]
    simp
  · change inner ℝ (scalarColumn c) 0 + inner ℝ 0 (signedColumn s j d) = _
    simp
  · change inner ℝ 0 (scalarColumn d) + inner ℝ (signedColumn s i c) 0 = _
    simp
  · change inner ℝ (0 : NativeZeroValue) 0 +
      inner ℝ (signedColumn s i c) (signedColumn s j d) = _
    rw [inner_zero_left, zero_add, inner_signed_columns s hs]
    simp

private def columnIndex : Fin 12 ≃ TargetColumn :=
  (Fintype.equivFinOfCardEq (by
    change Fintype.card (Color ⊕ (Fin 3 × Color)) = 12
    simp [Color, original_coefficient_dimension_eq_three])).symm

private def constantTargetMap (s : ℝ) : H12 →ₗ[ℝ] NativeTargetValue :=
  (EuclideanSpace.basisFun (Fin 12) ℝ).toBasis.constr ℝ (fun i => targetColumn s (columnIndex i))

private theorem constantTargetMap_on_column (s : ℝ) (i : Fin 12) :
    constantTargetMap s ((EuclideanSpace.basisFun (Fin 12) ℝ).toBasis i) =
      targetColumn s (columnIndex i) :=
  (EuclideanSpace.basisFun (Fin 12) ℝ).toBasis.constr_basis ℝ _ i

private theorem constantTargetMap_basis_orth (s : ℝ) (hs : s * s = 1) :
    Orthonormal ℝ (constantTargetMap s ∘ (EuclideanSpace.basisFun (Fin 12) ℝ).toBasis) := by
  have he : constantTargetMap s ∘ (EuclideanSpace.basisFun (Fin 12) ℝ).toBasis =
      fun i => targetColumn s (columnIndex i) := funext (constantTargetMap_on_column s)
  rw [he]
  exact (target_columns_orthonormal s hs).comp columnIndex columnIndex.injective

private def constantTargetFrame (s : ℝ) (hs : s * s = 1) :
    H12 →ₗᵢ[ℝ] NativeTargetValue :=
  (constantTargetMap s).isometryOfOrthonormal
    (v := (EuclideanSpace.basisFun (Fin 12) ℝ).toBasis)
    (EuclideanSpace.basisFun (Fin 12) ℝ).orthonormal (constantTargetMap_basis_orth s hs)

private theorem constantTargetFrame_on_column (s : ℝ) (hs : s * s = 1) (i : Fin 12) :
    constantTargetFrame s hs ((EuclideanSpace.basisFun (Fin 12) ℝ) i) =
      targetColumn s (columnIndex i) :=
  constantTargetMap_on_column s i


private theorem word_eq_iff (w z : Fin 2 → Fin 4) :
    w = z ↔ w 0 = z 0 ∧ w 1 = z 1 := by
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1⟩
  · rintro ⟨h0, h1⟩
    funext k
    fin_cases k
    · exact h0
    · exact h1

private theorem wedge_column_value (l : Fin 6) (c d : Color) (w : Fin 2 → Fin 4) :
    wedgeColumn l c (w, d) =
      pairSign (w 0) (w 1) l * (if d = c then 1 else 0) := by
  have hf : w = pairWord l false ↔ w 0 = ASDGeometry.pairFirst l ∧
      w 1 = ASDGeometry.pairSecond l := word_eq_iff w (pairWord l false)
  have hr : w = pairWord l true ↔ w 0 = ASDGeometry.pairSecond l ∧
      w 1 = ASDGeometry.pairFirst l := word_eq_iff w (pairWord l true)
  change (EuclideanSpace.single (pairWord l false, c) (1 : ℝ)) (w, d) -
    (EuclideanSpace.single (pairWord l true, c) (1 : ℝ)) (w, d) = _
  simp only [PiLp.single_apply, Prod.mk.injEq, hf, hr, pairSign]
  by_cases h : d = c <;> simp [h]

private theorem signed_column_value (s : ℝ) (i : Fin 3) (c d : Color) (w : Fin 2 → Fin 4) :
    signedColumn s i c (w, d) =
      (1 / 2 : ℝ) * (pairSign (w 0) (w 1) (low i) * (if d = c then 1 else 0) +
        s * (pairSign (w 0) (w 1) (high i) * (if d = c then 1 else 0))) := by
  change (1 / 2 : ℝ) * (wedgeColumn (low i) c (w, d) +
    s * wedgeColumn (high i) c (w, d)) = _
  rw [wedge_column_value, wedge_column_value]

section PhysicalColumns

variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} disk ν omega)

private def fiberRead (q : ASDGeometry.Complement S.completion) :
    ASDAdjoint.Fiber S.bundle q →ₗᵢ[ℝ] EuclideanSpace ℝ Color := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  exact originalFiberIsometry (V := ASDAdjoint.Fiber S.bundle)
    ASDAdjoint.AdjointModel q ASDDomains.coefficientBasis

private theorem fiberRead_surjective (q : ASDGeometry.Complement S.completion) :
    Function.Surjective (fiberRead S q) := by
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let b := ASDDomains.coefficientBasis.map
    (CovariantSobolev.fiberCoordinates ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber S.bundle)
      q).symm.toLinearEquiv
  let _ : FiniteDimensional ℝ (ASDAdjoint.Fiber S.bundle q) := b.finiteDimensional_of_finite
  have hdim : Module.finrank ℝ (ASDAdjoint.Fiber S.bundle q) =
      Module.finrank ℝ (EuclideanSpace ℝ Color) :=
    (Module.finrank_eq_card_basis b).trans finrank_euclideanSpace.symm
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
    (f := (fiberRead S q).toLinearMap)).mp (fiberRead S q).injective

/-- The original wedge expansion recovers the full ordered CFC coordinate array
from the six literal pair reads. -/
private theorem two_read_from_pairs (q : ASDGeometry.Complement S.completion)
    (F : NativeTwoForm S q) (w : Fin 2 → Fin 4) (d : Color) :
    (nativeTwoRead S q F) (w, d) =
      ∑ l : Fin 6, pairSign (w 0) (w 1) l * nativePairCoefficient (nativeTwoRead S q F) l d := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let e := CovariantSobolev.metricFrame S.metricData.metric q
  let read : ASDAdjoint.Fiber S.bundle q →ₗ[ℝ] ℝ :=
    (EuclideanSpace.projₗ d).comp (fiberRead S q).toLinearMap
  have hw : (fun j => e (w j)) = ![e (w 0), e (w 1)] := by
    funext j
    fin_cases j <;> rfl
  have hp (l : Fin 6) : nativePairCoefficient (nativeTwoRead S q F) l d =
      read (F ![e (ASDGeometry.pairFirst l), e (ASDGeometry.pairSecond l)]) :=
    nativePairCoefficient_nativeTwoRead S q F l d
  change read (F (fun j => e (w j))) = _
  rw [hw, alternating_pair_expansion F e (w 0) (w 1), map_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [map_smul, hp]; rfl

/-- Every fixed signed column is an actual normalized self-dual projection
on the original metric frame and original CFC fiber read. -/
private theorem signed_column_mem (q : ASDGeometry.Complement S.completion)
    (i : Fin 3) (c : Color) :
    signedColumn (preferredOrientationSign S.completion q) i c ∈ nativeSelfDualValues S q := by
  let G := S.completion
  let g := S.metricData.metric
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let e := CovariantSobolev.metricFrame g q
  let s := preferredOrientationSign G q
  let B : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) q) :=
    (originalMetricONB g q).toBasis.map (toNative g q)
  have hB (a : Fin 4) : B a = e a := by
    simp [B, e, originalMetricONB_full_value]
  let _ : FiniteDimensional ℝ (TangentSpace (𝓡 4) q) := B.finiteDimensional_of_finite
  let cov (a : Fin 4) : TangentSpace (𝓡 4) q →L[ℝ] ℝ := (B.coord a).toContinuousLinearMap
  have hcov (a b : Fin 4) : cov a (e b) = unitVec b a := by
    change B.repr (e b) a = unitVec b a
    rw [← hB b, B.repr_self]
    simp [Finsupp.single_apply, unitVec, eq_comm]
  let pair (l : Fin 6) := ![e (ASDGeometry.pairFirst l), e (ASDGeometry.pairSecond l)]
  obtain ⟨z, hz⟩ := fiberRead_surjective S q (EuclideanSpace.single c 1)
  let F : NativeTwoForm S q :=
    (realCovectorWedge (cov (ASDGeometry.pairFirst (low i)))
      (cov (ASDGeometry.pairSecond (low i)))).smulRight z
  have hF (l : Fin 6) : F (pair l) = if l = low i then z else 0 := by
    change (realCovectorWedge (cov (ASDGeometry.pairFirst (low i)))
      (cov (ASDGeometry.pairSecond (low i)))).smulRight z (pair l) = _
    rw [ContinuousAlternatingMap.smulRight_apply]
    have hw : realCovectorWedge (cov (ASDGeometry.pairFirst (low i)))
        (cov (ASDGeometry.pairSecond (low i))) (pair l) =
          wedgeCoeff (unitVec (ASDGeometry.pairFirst l)) (unitVec (ASDGeometry.pairSecond l))
            (low i) := by
      dsimp only [pair]
      rw [wedge_value, hcov, hcov, hcov, hcov]
      simp only [wedgeCoeff]
      ring
    rw [hw, pair_unit_wedge]
    by_cases h : l = low i
    · rw [ite_eq_left h.symm, one_smul, ite_eq_left h]
    · rw [ite_eq_right (Ne.symm h), zero_smul, ite_eq_right h]
  have hstar (l : Fin 6) :
      ASDGeometry.hodgeAt G g q F (pair l) =
        s • F (pair (ASDGeometry.complementaryPair l)) := by
    simpa only [e, s, pair, pair_unit_wedge, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] using
        native_hodge_on_metricFrame G g q F (ASDGeometry.pairFirst l) (ASDGeometry.pairSecond l)
  let R : NativeTwoForm S q := (1 / 2 : ℝ) • (F + ASDGeometry.hodgeAt G g q F)
  have hraw (l : Fin 6) (d : Color) :
      nativePairCoefficient (nativeTwoRead S q R) l d =
        (1 / 2 : ℝ) * ((if l = low i then 1 else 0) * (if d = c then 1 else 0) +
          s * ((if l = high i then 1 else 0) * (if d = c then 1 else 0))) := by
    let read : ASDAdjoint.Fiber S.bundle q →ₗ[ℝ] ℝ :=
      (EuclideanSpace.projₗ d).comp (fiberRead S q).toLinearMap
    have hread : read z = if d = c then 1 else 0 := by
      change fiberRead S q z d = _
      rw [hz]
      simp [PiLp.single_apply]
    have hselector (k : Fin 6) : read (if l = k then z else 0) =
        (if l = k then 1 else 0) * (if d = c then 1 else 0) := by
      by_cases h : l = k
      · simp [h, hread]
      · simp [h]
    rw [nativePairCoefficient_nativeTwoRead]
    change read (R (pair l)) = _
    simp only [R, ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply,
      hstar, hF, complement_eq_low_iff, map_smul, map_add, hselector, smul_eq_mul]
  have hcolumn : signedColumn s i c = nativeTwoRead S q R := by
    apply PiLp.ext
    rintro ⟨w, d⟩
    change Fin 2 → Fin 4 at w
    rw [signed_column_value, two_read_from_pairs S q R w d]
    simp only [hraw]
    let f := fun l : Fin 6 => pairSign (w 0) (w 1) l
    let δ : ℝ := if d = c then 1 else 0
    change (1 / 2 : ℝ) * (f (low i) * δ + s * (f (high i) * δ)) =
      ∑ l : Fin 6, f l * ((1 / 2 : ℝ) * ((if l = low i then 1 else 0) * δ +
        s * ((if l = high i then 1 else 0) * δ)))
    calc
      _ = ∑ l : Fin 6,
          ((if l = low i then (1 / 2 : ℝ) * f (low i) * δ else 0) +
            (if l = high i then (1 / 2 : ℝ) * s * f (high i) * δ else 0)) := by
          rw [Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          ring
      _ = _ := by
          apply Finset.sum_congr rfl
          intro l _
          by_cases hl : l = low i
          · subst l
            simp only [ite_true, low_ne_high, ite_false, one_mul, zero_mul, mul_zero, add_zero]
            ring
          · by_cases hh : l = high i
            · subst l
              have hne : high i ≠ low i := (low_ne_high i i).symm
              simp only [hne, ite_false, ite_true, zero_mul, one_mul, zero_add]
              ring
            · simp [hl, hh]
  change signedColumn s i c ∈ _
  rw [hcolumn]
  exact original_selfdual_projection_value_mem_native_fiber S q F

private theorem constant_frame_mem (q : ASDGeometry.Complement S.completion) (s : ℝ)
    (hs : s * s = 1) (hq : preferredOrientationSign S.completion q = s) (v : H12) :
    constantTargetFrame s hs v ∈ nativeTargetValues S q := by
  let b := EuclideanSpace.basisFun (Fin 12) ℝ
  have hcol (i : Fin 12) : targetColumn s (columnIndex i) ∈ nativeTargetValues S q := by
    generalize h : columnIndex i = a
    rcases a with c | ⟨j, c⟩
    · exact (nativeSelfDualValues S q).zero_mem
    · change signedColumn s j c ∈ nativeSelfDualValues S q
      rw [← hq]
      exact signed_column_mem S q j c
  rw [← b.toBasis.sum_repr v, map_sum]
  apply (nativeTargetValues S q).sum_mem
  intro i _
  rw [map_smul]
  change (b.toBasis.repr v) i •
      constantTargetFrame s hs ((EuclideanSpace.basisFun (Fin 12) ℝ) i) ∈
    nativeTargetValues S q
  rw [constantTargetFrame_on_column]
  exact (nativeTargetValues S q).smul_mem _ (hcol i)

end PhysicalColumns


/-- The two Borel sign pieces share constant columns in the actual target
coordinates. Inner products with those same columns give the inverse read. -/
theorem the_original_asd_uses_an_actual_measurable_self_dual_target_frame :
    ExpectedOriginalASDUsesAnActualMeasurableSelfDualTargetFrame.{u} := by
  classical
  intro K disk ν omega S G P H b sign hSign
  let _ : MeasurableSpace P := borel P
  let positive : H →ₗᵢ[ℝ] NativeTargetValue := constantTargetFrame 1 (by norm_num)
  let negative : H →ₗᵢ[ℝ] NativeTargetValue := constantTargetFrame (-1) (by norm_num)
  let frame (q : P) := if sign q = 1 then positive else negative
  have hsign (q : P) : sign q = 1 ∨ sign q = -1 := by
    change preferredOrientationSign G q = 1 ∨ preferredOrientationSign G q = -1
    unfold preferredOrientationSign
    split <;> simp
  have hMem (q : P) (v : H) : frame q v ∈ nativeTargetValues S q := by
    by_cases h : sign q = 1
    · simpa only [frame, ite_eq_left h, positive] using
        constant_frame_mem S q 1 (by norm_num) h v
    · simpa only [frame, ite_eq_right h, negative] using
        constant_frame_mem S q (-1) (by norm_num) ((hsign q).resolve_left h) v
  have hRange (q : P) : Set.range (frame q) = (nativeTargetValues S q : Set NativeTargetValue) :=
    same_twelve_frame_range_is_the_native_target_fiber S q (frame q) (hMem q)
  have hSame (q q' : P) (h : sign q = sign q') : frame q = frame q' := by
    simp only [frame, h]
  let signs : Set P := {q | sign q = 1}
  have hSet : MeasurableSet signs := (measurableSet_singleton (1 : ℝ)).preimage hSign
  have hMeas (v : H) : Measurable (fun q => frame q v) := by
    have hfun : (fun q => frame q v) = signs.piecewise (fun _ => positive v)
        (fun _ => negative v) := by
      funext q
      by_cases hq : sign q = 1 <;> simp [frame, Set.piecewise, signs, hq]
    rw [hfun]
    exact Measurable.piecewise hSet measurable_const measurable_const
  let read (L : H →ₗᵢ[ℝ] NativeTargetValue) : NativeTargetValue →L[ℝ] H :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 12 => ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i => innerSL ℝ (L (b i)))
  let adj (q : P) (w : NativeTargetValue) := read (frame q) w
  have hAdjMeas (w : NativeTargetValue) : Measurable (fun q => adj q w) := by
    have hfun : (fun q => adj q w) = signs.piecewise (fun _ => read positive w)
        (fun _ => read negative w) := by
      funext q
      by_cases hq : sign q = 1 <;> simp [adj, frame, Set.piecewise, signs, hq]
    rw [hfun]
    exact Measurable.piecewise hSet measurable_const measurable_const
  have hLeft (q : P) (v : H) : adj q (frame q v) = v := by
    apply PiLp.ext
    intro i
    change inner ℝ (frame q (b i)) (frame q v) = v i
    rw [(frame q).inner_map_map]
    change inner ℝ ((EuclideanSpace.basisFun (Fin 12) ℝ) i) v = v i
    simpa only [EuclideanSpace.basisFun_repr] using
      ((EuclideanSpace.basisFun (Fin 12) ℝ).repr_apply_apply v i).symm
  refine ⟨frame, hRange, hSame, hMeas, fun v => (hMeas v).aestronglyMeasurable,
    hAdjMeas, hLeft, ?_⟩
  intro q w hw
  change frame q (adj q w) = w
  change w ∈ (nativeTargetValues S q : Set NativeTargetValue) at hw
  rw [← hRange q] at hw
  obtain ⟨v, rfl⟩ := hw
  rw [hLeft q v]

end KnotHolonomy.ProofExecution20261113.OriginalASDUsesAnActualMeasurableSelfDualTargetFrame
