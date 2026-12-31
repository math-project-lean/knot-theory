import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section
open Set Function Filter KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped BigOperators Pointwise ContDiff InnerProductSpace _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.S4RadialParallelGaugeCurvatureJet

private def recordBoundary (stage : String) : IO Unit := do
  IO.eprintln s!"B692:{stage}:NOT_PASS {← IO.monoMsNow}"

run_cmd recordBoundary "BEGIN"

private abbrev Coord := E4 × E4
private abbrev Fiber := EuclideanSpace ℂ (Fin 8)
private abbrev Op := Fiber →L[ℂ] Fiber

private def frameVector (i : Fin 4) : Coord := (S4StereographicMetric.basis i, 0)

private def directional (i : Fin 4) (Q : Coord → Op) (z : Coord) : Op :=
  fderiv ℝ Q z (frameVector i)

private def covariant (A : Fin 4 → Coord → Op) (i : Fin 4) (Q : Coord → Op) (z : Coord) : Op :=
  directional i Q z + A i z * Q z

private def curvature (A : Fin 4 → Coord → Op) (i j : Fin 4) (z : Coord) : Op :=
  directional i (A j) z - directional j (A i) z + A i z * A j z - A j z * A i z

private def gauged (Γ : Fin 4 → Coord → Op) (R : Coord → Op) (i : Fin 4) (z : Coord) : Op :=
  star (R z) * (directional i R z + Γ i z * R z)

private def starReal : Op →L[ℝ] Op := (starL' ℝ : Op ≃L[ℝ] Op).toContinuousLinearMap

private theorem op_star_add (P Q : Op) : star (P + Q) = star P + star Q :=
  map_add starReal P Q

private theorem op_smul_mul (a : ℝ) (P Q : Op) : (a • P) * Q = a • (P * Q) := by
  apply ContinuousLinearMap.ext
  intro v
  rfl

private theorem op_mul_smul (P Q : Op) (a : ℝ) : P * (a • Q) = a • (P * Q) := by
  apply ContinuousLinearMap.ext
  intro v
  change P (a • Q v) = a • P (Q v)
  exact P.map_smul_of_tower a (Q v)

private theorem op_mul_neg (P Q : Op) : P * (-Q) = -(P * Q) := by
  apply ContinuousLinearMap.ext
  intro v
  change P (-(Q v)) = -(P (Q v))
  exact P.map_neg (Q v)

private theorem op_neg_mul (P Q : Op) : (-P) * Q = -(P * Q) := by
  apply ContinuousLinearMap.ext
  intro v
  rfl

private theorem directional_smooth {Ω : Set Coord} (hΩ : IsOpen Ω) {Q : Coord → Op}
    (hQ : ContDiffOn ℝ ∞ Q Ω) (i : Fin 4) : ContDiffOn ℝ ∞ (directional i Q) Ω :=
  (hQ.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const

private theorem directional_add {f g : Coord → Op} {z : Coord} (i : Fin 4)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    directional i (fun w => f w + g w) z = directional i f z + directional i g z := by
  change (fderiv ℝ (f + g) z) (frameVector i) = _
  rw [(hf.hasFDerivAt.add hg.hasFDerivAt).fderiv]
  rfl

private theorem directional_mul {f g : Coord → Op} {z : Coord} (i : Fin 4)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    directional i (fun w => f w * g w) z = f z * directional i g z + directional i f z * g z := by
  unfold directional
  rw [fderiv_fun_mul' hf hg]
  rfl

private theorem directional_star {f : Coord → Op} {z : Coord} (i : Fin 4)
    (hf : DifferentiableAt ℝ f z) :
    directional i (fun w => star (f w)) z = star (directional i f z) :=
  DFunLike.congr_fun (starReal.hasFDerivAt.comp z hf.hasFDerivAt).fderiv (frameVector i)

private theorem directional_congr {Ω : Set Coord} (hΩ : IsOpen Ω) {f g : Coord → Op}
    (h : EqOn f g Ω) {z : Coord} (hz : z ∈ Ω) (i : Fin 4) :
    directional i f z = directional i g z := by
  have hNear : ∀ᶠ w in 𝓝 z, w ∈ Ω := hΩ.mem_nhds hz
  have he : f =ᶠ[𝓝 z] g := hNear.mono fun _ hw => h hw
  exact DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) (frameVector i)

private theorem covariant_smooth {Ω : Set Coord} (hΩ : IsOpen Ω) {A : Fin 4 → Coord → Op}
    (hA : ∀ i, ContDiffOn ℝ ∞ (A i) Ω) {Q : Coord → Op} (hQ : ContDiffOn ℝ ∞ Q Ω)
    (i : Fin 4) : ContDiffOn ℝ ∞ (covariant A i Q) Ω :=
  (directional_smooth hΩ hQ i).add ((hA i).mul hQ)

private theorem covariant_congr {Ω : Set Coord} (hΩ : IsOpen Ω)
    (A : Fin 4 → Coord → Op) {f g : Coord → Op} (h : EqOn f g Ω) {z : Coord}
    (hz : z ∈ Ω) (i : Fin 4) : covariant A i f z = covariant A i g z := by
  unfold covariant
  rw [directional_congr hΩ h hz, h hz]

private theorem directional_commutes {Ω : Set Coord} (hΩ : IsOpen Ω)
    {Q : Coord → Op} (hQ : ContDiffOn ℝ ∞ Q Ω) {z : Coord} (hz : z ∈ Ω) (i j : Fin 4) :
    directional i (directional j Q) z = directional j (directional i Q) z := by
  have hQ' : ContDiffAt ℝ ∞ Q z := hQ.contDiffAt (hΩ.mem_nhds hz)
  have hDOn : ContDiffOn ℝ ∞ (fderiv ℝ Q) Ω := hQ.fderiv_of_isOpen hΩ (by simp)
  have hD : DifferentiableAt ℝ (fderiv ℝ Q) z :=
    (hDOn.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)
  have hRead (i j : Fin 4) : directional i (directional j Q) z =
      (fderiv ℝ (fderiv ℝ Q) z (frameVector i)) (frameVector j) := by
    have hc : HasFDerivAt (fun _ : Coord => frameVector j) (0 : Coord →L[ℝ] Coord) z :=
      hasFDerivAt_const (frameVector j) z
    have hd := HasFDerivAt.clm_apply hD.hasFDerivAt hc
    calc
      directional i (directional j Q) z =
          ((fderiv ℝ Q z).comp (0 : Coord →L[ℝ] Coord) +
            (fderiv ℝ (fderiv ℝ Q) z).flip (frameVector j)) (frameVector i) :=
        DFunLike.congr_fun hd.fderiv (frameVector i)
      _ = _ := by
        change (fderiv ℝ Q z) ((0 : Coord →L[ℝ] Coord) (frameVector i)) +
          (fderiv ℝ (fderiv ℝ Q) z (frameVector i)) (frameVector j) = _
        rw [zero_apply, map_zero, zero_add]
  rw [hRead, hRead]
  exact (hQ'.isSymmSndFDerivAt (by simp)) (frameVector i) (frameVector j)

private theorem covariant_commutator {Ω : Set Coord} (hΩ : IsOpen Ω)
    {A : Fin 4 → Coord → Op} (hA : ∀ i, ContDiffOn ℝ ∞ (A i) Ω)
    {Q : Coord → Op} (hQ : ContDiffOn ℝ ∞ Q Ω) {z : Coord} (hz : z ∈ Ω)
    (i j : Fin 4) :
    covariant A i (covariant A j Q) z - covariant A j (covariant A i Q) z =
      curvature A i j z * Q z := by
  have dAt {f : Coord → Op} (hf : ContDiffOn ℝ ∞ f Ω) : DifferentiableAt ℝ f z :=
    (hf.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)
  have hSplit (i j : Fin 4) :
      directional i (covariant A j Q) z =
        directional i (directional j Q) z + directional i (fun w => A j w * Q w) z :=
    directional_add i (dAt (directional_smooth hΩ hQ j)) (dAt ((hA j).mul hQ))
  have hTerm (i j : Fin 4) : covariant A i (covariant A j Q) z =
      directional i (directional j Q) z + (A j z * directional i Q z +
        directional i (A j) z * Q z) + A i z * (directional j Q z + A j z * Q z) := by
    unfold covariant
    rw [show directional i (fun w => directional j Q w + A j w * Q w) z = _ from hSplit i j,
      directional_mul i (dAt (hA j)) (dAt hQ)]
  rw [hTerm i j, hTerm j i, directional_commutes hΩ hQ hz i j]
  unfold curvature
  simp only [add_mul, sub_mul, mul_add, mul_assoc]
  abel

private theorem gauge_smooth {Ω : Set Coord} (hΩ : IsOpen Ω)
    {Γ : Fin 4 → Coord → Op} {R : Coord → Op}
    (hΓ : ∀ i, ContDiffOn ℝ ∞ (Γ i) Ω) (hR : ContDiffOn ℝ ∞ R Ω) (i : Fin 4) :
    ContDiffOn ℝ ∞ (gauged Γ R i) Ω :=
  (starReal.contDiff.comp_contDiffOn hR).mul
    ((directional_smooth hΩ hR i).add ((hΓ i).mul hR))

private theorem gauge_skew {Ω : Set Coord} (hΩ : IsOpen Ω)
    {Γ : Fin 4 → Coord → Op} {R : Coord → Op} (hR : ContDiffOn ℝ ∞ R Ω)
    (hSkew : ∀ i z, z ∈ Ω → star (Γ i z) = -(Γ i z))
    (hUn : ∀ z ∈ Ω, star (R z) * R z = (1 : Op))
    (i : Fin 4) {z : Coord} (hz : z ∈ Ω) :
    star (gauged Γ R i z) = -(gauged Γ R i z) := by
  have hRAt := (hR.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)
  have hs : ContDiffOn ℝ ∞ (fun w => star (R w)) Ω := starReal.contDiff.comp_contDiffOn hR
  have hsAt := (hs.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)
  have hU := directional_congr hΩ (f := fun w => star (R w) * R w)
    (g := fun _ => (1 : Op)) hUn hz i
  have hConst : directional i (fun _ : Coord => (1 : Op)) z = 0 := by
    simp [directional]
  rw [directional_mul i hsAt hRAt, directional_star i hRAt, hConst] at hU
  have hFlip : star (directional i R z) * R z = -(star (R z) * directional i R z) :=
    eq_neg_of_add_eq_zero_left (by simpa only [add_comm] using hU)
  unfold gauged
  rw [star_mul, star_star, op_star_add, star_mul, hSkew i z hz, add_mul, hFlip,
    op_mul_neg, op_neg_mul, mul_assoc, mul_add, neg_add]

private theorem gauge_first {Ω : Set Coord} (hΩ : IsOpen Ω)
    {Γ : Fin 4 → Coord → Op} {R Q : Coord → Op} (hR : ContDiffOn ℝ ∞ R Ω)
    (hUn : ∀ z ∈ Ω, R z * star (R z) = (1 : Op))
    (hQ : ContDiffOn ℝ ∞ Q Ω) (i : Fin 4) {z : Coord} (hz : z ∈ Ω) :
    covariant Γ i (fun w => R w * Q w) z = R z * covariant (gauged Γ R) i Q z := by
  have hRAt := (hR.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)
  have hQAt := (hQ.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)
  have hRA : R z * gauged Γ R i z = directional i R z + Γ i z * R z := by
    simp [gauged, ← mul_assoc, hUn z hz]
  unfold covariant
  rw [directional_mul i hRAt hQAt, mul_add, ← mul_assoc (R z) (gauged Γ R i z), hRA]
  noncomm_ring

private theorem gauge_second {Ω : Set Coord} (hΩ : IsOpen Ω)
    {Γ : Fin 4 → Coord → Op} {R Q : Coord → Op}
    (hΓ : ∀ i, ContDiffOn ℝ ∞ (Γ i) Ω) (hR : ContDiffOn ℝ ∞ R Ω)
    (hUn : ∀ z ∈ Ω, R z * star (R z) = (1 : Op))
    (hQ : ContDiffOn ℝ ∞ Q Ω) (i j : Fin 4) {z : Coord} (hz : z ∈ Ω) :
    covariant Γ i (covariant Γ j (fun w => R w * Q w)) z =
      R z * covariant (gauged Γ R) i (covariant (gauged Γ R) j Q) z := by
  have hEq : EqOn (covariant Γ j (fun w => R w * Q w))
      (fun w => R w * covariant (gauged Γ R) j Q w) Ω :=
    fun _ hw => gauge_first hΩ hR hUn hQ j hw
  rw [covariant_congr hΩ Γ hEq hz]
  exact gauge_first hΩ hR hUn (covariant_smooth hΩ (gauge_smooth hΩ hΓ hR) hQ j) i hz

private theorem gauge_curvature {Ω : Set Coord} (hΩ : IsOpen Ω)
    {Γ : Fin 4 → Coord → Op} {R : Coord → Op}
    (hΓ : ∀ i, ContDiffOn ℝ ∞ (Γ i) Ω) (hR : ContDiffOn ℝ ∞ R Ω)
    (hLeft : ∀ z ∈ Ω, star (R z) * R z = (1 : Op))
    (hRight : ∀ z ∈ Ω, R z * star (R z) = (1 : Op))
    (i j : Fin 4) {z : Coord} (hz : z ∈ Ω) :
    curvature (gauged Γ R) i j z = star (R z) * curvature Γ i j z * R z := by
  let Q : Coord → Op := fun _ => 1
  let RQ : Coord → Op := fun w => R w * Q w
  have hQ : ContDiffOn ℝ ∞ Q Ω := contDiffOn_const
  have hc := covariant_commutator hΩ hΓ (Q := RQ) (hR.mul hQ) hz i j
  have ha := covariant_commutator hΩ (gauge_smooth hΩ hΓ hR) hQ hz i j
  change covariant Γ i (covariant Γ j (fun w => R w * Q w)) z -
      covariant Γ j (covariant Γ i (fun w => R w * Q w)) z = _ at hc
  rw [gauge_second hΩ hΓ hR hRight hQ i j hz,
    gauge_second hΩ hΓ hR hRight hQ j i hz, ← mul_sub, ha] at hc
  have hConj : R z * curvature (gauged Γ R) i j z = curvature Γ i j z * R z := by
    simpa only [RQ, Q, mul_one] using hc
  have h := congrArg (fun v => star (R z) * v) hConj
  simpa only [← mul_assoc, hLeft z hz, one_mul] using h

run_cmd recordBoundary "SAME_REAL_ADJOINT_AND_CURVATURE_CONJUGATION"

private theorem coordinate_reconstruction (x : E4) :
    (∑ i : Fin 4, x i • frameVector i) = (x, 0) := by
  let b : OrthonormalBasis (Fin 4) ℝ E4 := EuclideanSpace.basisFun (Fin 4) ℝ
  have h : (∑ i : Fin 4, x i • S4StereographicMetric.basis i) = x := by
    simpa only [b, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr,
      S4StereographicMetric.basis] using b.sum_repr x
  apply Prod.ext
  · simpa only [Prod.fst_sum, frameVector, Prod.smul_fst] using h
  · simp [frameVector, Prod.snd_sum]

private theorem gauge_radial {Γ : Fin 4 → Coord → Op} {R : Coord → Op} (z : Coord)
    (hR : fderiv ℝ R z (z.1, (0 : E4)) = -((∑ i : Fin 4, z.1 i • Γ i z) * R z)) :
    (∑ i : Fin 4, z.1 i • gauged Γ R i z) = (0 : Op) := by
  have hD : (∑ i : Fin 4, z.1 i • directional i R z) = fderiv ℝ R z (z.1, (0 : E4)) := by
    rw [← coordinate_reconstruction z.1, map_sum]
    simp only [directional, map_smul]
  calc
    (∑ i : Fin 4, z.1 i • gauged Γ R i z) =
        ∑ i : Fin 4, star (R z) * (z.1 i • directional i R z + (z.1 i • Γ i z) * R z) := by
      apply Finset.sum_congr rfl
      intro i _
      let a : ℝ := z.1 i
      change a • (star (R z) * (directional i R z + Γ i z * R z)) =
        star (R z) * (a • directional i R z + (a • Γ i z) * R z)
      rw [← op_mul_smul, smul_add, op_smul_mul]
    _ = star (R z) * ((∑ i : Fin 4, z.1 i • directional i R z) +
        (∑ i : Fin 4, z.1 i • Γ i z) * R z) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_mul]
    _ = 0 := by rw [hD, hR, neg_add_cancel, mul_zero]

private theorem basis_weighted_sum (F : Fin 4 → Op) (i : Fin 4) :
    (∑ j : Fin 4, (S4StereographicMetric.basis i) j • F j) = F i := by
  classical
  have h (j : Fin 4) : (S4StereographicMetric.basis i) j =
      if j = i then (1 : ℝ) else 0 := by
    simp [S4StereographicMetric.basis, PiLp.single_apply]
  calc
    _ = ∑ j : Fin 4, ((if j = i then (1 : ℝ) else 0) • F j) := by
      exact Finset.sum_congr rfl fun j _ => by rw [← h]
    _ = F i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        rw [ite_eq_right hj]
        exact zero_smul ℝ (F j)
      · intro hi
        exact (hi (Finset.mem_univ i)).elim

private theorem ray_contracts {Ω : Set Coord} (hΩ : IsOpen Ω) {A : Fin 4 → Coord → Op}
    (hA : ∀ i, ContDiffOn ℝ ∞ (A i) Ω)
    (hRad : ∀ z ∈ Ω, (∑ i : Fin 4, z.1 i • A i z) = (0 : Op))
    (y : E4) (hy : ((0 : E4), y) ∈ Ω) (v : E4) :
    (∑ i : Fin 4, v i • A i (0,y)) = 0 ∧
    (∑ i : Fin 4, v i • fderiv ℝ (A i) (0,y) (v, (0 : E4))) = 0 := by
  let line : ℝ → Coord := fun t => (t • v,y)
  let F : ℝ → Op := fun t => ∑ i : Fin 4, v i • A i (line t)
  have hline0 : line 0 = (0,y) := by simp [line]
  have hline : HasDerivAt line (v, (0 : E4)) 0 := by
    let L : ℝ →L[ℝ] Coord := (ContinuousLinearMap.toSpanSingleton ℝ v).prod 0
    have h : HasFDerivAt (fun t : ℝ => L t + ((0 : E4),y)) L 0 :=
      (L.hasFDerivAt (x := 0)).add_const ((0 : E4),y)
    have hEq : (fun t : ℝ => L t + ((0 : E4),y)) = line := by
      funext t
      apply Prod.ext
      · simp [L, line]
      · simp [L, line]
    rw [hEq] at h
    simpa [L] using h.hasDerivAt
  have hNear : ∀ᶠ t in 𝓝 (0 : ℝ), line t ∈ Ω := by
    have ht := hline.continuousAt.tendsto
    rw [hline0] at ht
    exact ht.eventually (hΩ.mem_nhds hy)
  have hFD : HasDerivAt F (∑ i : Fin 4,
      v i • fderiv ℝ (A i) (0,y) (v, (0 : E4))) 0 := by
    change HasDerivAt (fun t => ∑ i : Fin 4, v i • A i (line t)) _ 0
    apply HasDerivAt.fun_sum
    intro i _
    have hAt := ((hA i).contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp)
    have hd := hAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline hline0.symm
    exact hd.const_smul (v i : ℝ)
  have hF' (t : ℝ) (ht : line t ∈ Ω) (hn : t ≠ 0) : F t = 0 := by
    have h := hRad (line t) ht
    have hz : t • F t = 0 := by
      change t • (∑ i : Fin 4, v i • A i (line t)) = 0
      rw [Finset.smul_sum]
      have he (i : Fin 4) : t • (v i • A i (line t)) = (line t).1 i • A i (line t) := by
        change t • ((v i : ℝ) • A i (line t)) = (t * (v i : ℝ)) • A i (line t)
        exact smul_smul _ _ _
      simpa only [he] using h
    exact (smul_eq_zero.mp hz).resolve_left hn
  have hPos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t :=
    self_mem_nhdsWithin
  have hPunctured : F =ᶠ[𝓝[>] (0 : ℝ)] (fun _ => (0 : Op)) := by
    filter_upwards [hNear.filter_mono nhdsWithin_le_nhds, hPos] with t ht ht0
    exact hF' t ht ht0.ne'
  have htend : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 (0 : Op)) :=
    tendsto_const_nhds.congr' hPunctured.symm
  have hF0 : F 0 = 0 :=
    tendsto_nhds_unique hFD.continuousAt.continuousWithinAt htend
  have hGerm : F =ᶠ[𝓝 (0 : ℝ)] (fun _ => (0 : Op)) := by
    filter_upwards [hNear] with t ht
    by_cases ht0 : t = 0
    · simpa only [ht0] using hF0
    · exact hF' t ht ht0
  have hd0 : deriv F 0 = 0 := by
    exact ((hasDerivAt_const (0 : ℝ) (0 : Op)).congr_of_eventuallyEq hGerm).deriv
  rw [hFD.deriv] at hd0
  exact ⟨by simpa only [F, hline0] using hF0, hd0⟩

private theorem center_radial_jet {Ω : Set Coord} (hΩ : IsOpen Ω) {A : Fin 4 → Coord → Op}
    (hA : ∀ i, ContDiffOn ℝ ∞ (A i) Ω)
    (hRad : ∀ z ∈ Ω, (∑ i : Fin 4, z.1 i • A i z) = (0 : Op))
    (y : E4) (hy : ((0 : E4), y) ∈ Ω) :
    (∀ i, A i (0,y) = 0) ∧
    (∀ i j, directional i (A j) (0,y) + directional j (A i) (0,y) = 0) ∧
    (∀ i, directional i (A i) (0,y) = 0) := by
  let b := S4StereographicMetric.basis
  let B (v w : E4) : Op := ∑ i : Fin 4, v i • fderiv ℝ (A i) (0,y) (w, (0 : E4))
  have hZero (i : Fin 4) : A i (0,y) = 0 := by
    have h := (ray_contracts hΩ hA hRad y hy (b i)).1
    rwa [basis_weighted_sum] at h
  have hB (i j : Fin 4) : B (b i) (b j) = directional j (A i) (0,y) := by
    exact basis_weighted_sum (fun k => fderiv ℝ (A k) (0,y) (b j, (0 : E4))) i
  have hBdiag (v : E4) : B v v = 0 := (ray_contracts hΩ hA hRad y hy v).2
  have hdiag (i : Fin 4) : directional i (A i) (0,y) = 0 := by
    rw [← hB i i, hBdiag]
  have haddl (v v' w : E4) : B (v + v') w = B v w + B v' w := by
    unfold B
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    let D : Op := fderiv ℝ (A i) (0,y) (w, (0 : E4))
    change ((v i : ℝ) + (v' i : ℝ)) • D = (v i : ℝ) • D + (v' i : ℝ) • D
    exact add_smul (v i : ℝ) (v' i : ℝ) D
  have haddr (v w w' : E4) : B v (w + w') = B v w + B v w' := by
    have hp : (w + w', (0 : E4)) = (w, (0 : E4)) + (w', (0 : E4)) := by simp
    simp only [B, hp, map_add, smul_add, Finset.sum_add_distrib]
  refine ⟨hZero, ?_, hdiag⟩
  intro i j
  have h := hBdiag (b j + b i)
  rw [haddl, haddr, haddr, hB, hB, hB, hB, hdiag, hdiag, zero_add, add_zero] at h
  exact h

run_cmd recordBoundary "RADIAL_TRACE_ON_SHORT_RAYS_AND_CENTRAL_FIRST_JET"

set_option linter.unusedTactic false in
theorem the_actual_parallel_frame_conjugates_the_normal_connection_and_reads_its_curvature_jet :
  let Z := E4 × E4;
  let F₈ := EuclideanSpace ℂ (Fin 8);
  let M := F₈ →L[ℂ] F₈;
  let d := fun (i : Fin 4) (Q : Z → M) (z : Z) =>
    fderiv ℝ Q z (S4StereographicMetric.basis i, (0 : E4));
  ∀ (r : ℝ) (Y : Set E4), 0 < r → IsOpen Y →
  let Ω := Metric.ball (0 : E4) r ×ˢ Y;
  ∀ (Γ : Fin 4 → Z → M) (R : Z → M),
    (∀ i, ContDiffOn ℝ ∞ (Γ i) Ω) →
    (∀ i z, z ∈ Ω → (Γ i z).adjoint = -(Γ i z)) →
    ContDiffOn ℝ ∞ R Ω →
    (∀ z ∈ Ω, (R z).adjoint * R z = (1 : M) ∧ R z * (R z).adjoint = (1 : M) ∧
      fderiv ℝ R z (z.1, (0 : E4)) = -((∑ i : Fin 4, z.1 i • Γ i z) * R z)) →
    (∀ y ∈ Y, R (0,y) = (1 : M)) →
  let A := fun (i : Fin 4) (z : Z) => (R z).adjoint * (d i R z + Γ i z * R z);
  let curv := fun (Λ : Fin 4 → Z → M) (i j : Fin 4) (z : Z) =>
    d i (Λ j) z - d j (Λ i) z + Λ i z * Λ j z - Λ j z * Λ i z;
  let nabla := fun (Λ : Fin 4 → Z → M) (i : Fin 4) (Q : Z → M) (z : Z) =>
    d i Q z + Λ i z * Q z;
  (∀ i, ContDiffOn ℝ ∞ (A i) Ω) ∧
  (∀ i z, z ∈ Ω → (A i z).adjoint = -(A i z)) ∧
  (∀ z ∈ Ω, (∑ i : Fin 4, z.1 i • A i z) = (0 : M)) ∧
  (∀ i j z, z ∈ Ω → curv A i j z = (R z).adjoint * curv Γ i j z * R z) ∧
  (∀ y ∈ Y, (∀ i, A i (0,y) = (0 : M)) ∧
    (∀ i j, d i (A j) (0,y) = (1 / 2 : ℝ) • curv Γ i j (0,y)) ∧
    (∑ i : Fin 4, d i (A i) (0,y)) = 0) ∧
  (∀ (Q : Z → M), ContDiffOn ℝ ∞ Q Ω →
    let RQ := fun z : Z => R z * Q z;
    (∀ i z, z ∈ Ω → nabla Γ i RQ z = R z * nabla A i Q z) ∧
    (∀ i j z, z ∈ Ω → nabla Γ i (nabla Γ j RQ) z = R z * nabla A i (nabla A j Q) z) ∧
    ∀ (gInv : Fin 4 → Fin 4 → Z → ℝ) (LC : Fin 4 → Fin 4 → Fin 4 → Z → ℝ)
      (V : Z → M),
    let operator := fun (Λ : Fin 4 → Z → M) (pot : Z → M) (q : Z → M) (z : Z) =>
      -(∑ i : Fin 4, ∑ j : Fin 4, gInv i j z •
        (nabla Λ i (nabla Λ j q) z - ∑ k : Fin 4, LC k i j z • nabla Λ k q z)) + pot z * q z;
    ∀ z ∈ Ω,
      (R z).adjoint * operator Γ V RQ z =
        operator A (fun w => (R w).adjoint * V w * R w) Q z) := by
  intro Z F₈ M d r Y hr hY Ω Γ R hΓ hSkew hR hUn hR0 A curv nabla
  have hΩ : IsOpen Ω := Metric.isOpen_ball.prod hY
  have hLeft (z : Z) (hz : z ∈ Ω) : star (R z) * R z = (1 : M) := (hUn z hz).1
  have hRight (z : Z) (hz : z ∈ Ω) : R z * star (R z) = (1 : M) := (hUn z hz).2.1
  have hA (i : Fin 4) : ContDiffOn ℝ ∞ (A i) Ω := gauge_smooth hΩ hΓ hR i
  have hASkew (i : Fin 4) (z : Z) (hz : z ∈ Ω) : (A i z).adjoint = -(A i z) :=
    gauge_skew hΩ hR hSkew hLeft i hz
  have hRad (z : Z) (hz : z ∈ Ω) : (∑ i : Fin 4, z.1 i • A i z) = (0 : M) :=
    gauge_radial z (hUn z hz).2.2
  have hCurv (i j : Fin 4) (z : Z) (hz : z ∈ Ω) :
      curv A i j z = (R z).adjoint * curv Γ i j z * R z :=
    gauge_curvature hΩ hΓ hR hLeft hRight i j hz
  refine ⟨hA, hASkew, hRad, hCurv, ?_, ?_⟩
  · intro y hy
    have hy0 : ((0 : E4), y) ∈ Ω := ⟨Metric.mem_ball_self hr, hy⟩
    obtain ⟨ha, hAnti, hTrace⟩ := center_radial_jet (A := A) hΩ hA hRad y hy0
    refine ⟨ha, ?_, Finset.sum_eq_zero (fun i _ => hTrace i)⟩
    intro i j
    have hAnt : d i (A j) (0,y) + d j (A i) (0,y) = 0 := hAnti i j
    have hNeg : d j (A i) (0,y) = -(d i (A j) (0,y)) :=
      eq_neg_of_add_eq_zero_left (by simpa only [add_comm] using hAnt)
    have hc : d i (A j) (0,y) - d j (A i) (0,y) = curv Γ i j (0,y) := by
      simpa only [curv, ha, zero_mul, add_zero, sub_zero, hR0 y hy,
        ContinuousLinearMap.adjoint_one, one_mul, mul_one] using hCurv i j (0,y) hy0
    rw [← hc, hNeg, sub_neg_eq_add, ← two_smul ℝ, smul_smul]
    norm_num
  · intro Q hQ RQ
    have h1 (i : Fin 4) (z : Z) (hz : z ∈ Ω) : nabla Γ i RQ z = R z * nabla A i Q z :=
      gauge_first hΩ hR hRight hQ i hz
    have h2 (i j : Fin 4) (z : Z) (hz : z ∈ Ω) :
        nabla Γ i (nabla Γ j RQ) z = R z * nabla A i (nabla A j Q) z :=
      gauge_second hΩ hΓ hR hRight hQ i j hz
    refine ⟨h1, h2, ?_⟩
    intro gInv LC V operator z hz
    have hCancel (B : M) : star (R z) * (R z * B) = B := by
      rw [← mul_assoc, hLeft z hz, one_mul]
    change star (R z) * operator Γ V RQ z =
      operator A (fun w => star (R w) * V w * R w) Q z
    let SΓ : M := ∑ i : Fin 4, ∑ j : Fin 4, gInv i j z •
      (nabla Γ i (nabla Γ j RQ) z - ∑ k : Fin 4, LC k i j z • nabla Γ k RQ z)
    let SA : M := ∑ i : Fin 4, ∑ j : Fin 4, gInv i j z •
      (nabla A i (nabla A j Q) z - ∑ k : Fin 4, LC k i j z • nabla A k Q z)
    have hLC (i j : Fin 4) :
        (∑ k : Fin 4, LC k i j z • nabla Γ k RQ z) =
        R z * (∑ k : Fin 4, LC k i j z • nabla A k Q z) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [h1 k z hz, op_mul_smul]
    have hTerm (i j : Fin 4) :
        gInv i j z • (nabla Γ i (nabla Γ j RQ) z - ∑ k : Fin 4, LC k i j z • nabla Γ k RQ z) =
        R z * (gInv i j z • (nabla A i (nabla A j Q) z - ∑ k : Fin 4, LC k i j z • nabla A k Q z)) := by
      rw [h2 i j z hz, hLC i j, ← mul_sub, op_mul_smul]
    have hSum : SΓ = R z * SA := by
      simp only [SΓ, SA]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => hTerm i j
    change star (R z) * (-SΓ + V z * (R z * Q z)) =
      -SA + (star (R z) * V z * R z) * Q z
    rw [hSum, mul_add, op_mul_neg, hCancel]
    simp only [mul_assoc]

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4RadialParallelGaugeCurvatureJet
