import KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalCoulombNormalization
import KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalCoulombCoefficientExtension
import KnotHolonomy.ProofExecution20261113.FourTorusExactFourierModeProjection
import KnotHolonomy.ProofExecution20261113.FourTorusFourierTailFromActualDerivatives
import KnotHolonomy.ProofExecution20261113.FourTorusPhysicalChartScalingAndFourier
import KnotHolonomy.ProofExecution20261113.OriginalASDParametrixGlobalGluing
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
open Set Function MeasureTheory Filter ContinuousLinearMap KnotHolonomy.FullContracts20261013
open scoped Topology ContDiff MeasureTheory ENNReal InnerProductSpace BigOperators Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix
universe u v w z

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"AGY17:{stage}:NOT_PASS {stamp}"
  IO.FS.withFile "AGY17_BOUNDARIES.log" .append fun out => do
    out.putStrLn message
    out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev FibreIndex := Fin 3 × Fin 4
private abbrev C12 := EuclideanSpace ℝ FibreIndex

section FourierGraphs
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
private abbrev Torus4 := UnitAddTorus (Fin 4)
private abbrev Haar4 : Measure Torus4 := volume
private abbrev H12 := Lp C12 2 Haar4
private abbrev HC := Lp ℂ 2 Haar4
private abbrev FirstSlots := Option (Fin 4)
private abbrev SecondSlots := Option (Fin 4 × Option (Fin 4))
private abbrev W1 := PiLp 2 (fun _ : FirstSlots => H12)
private abbrev W2 := PiLp 2 (fun _ : SecondSlots => H12)

private def coord (r : FibreIndex) : C12 →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) r)

private def fcRead (r : FibreIndex) (k : Fin 4 → ℤ) : H12 →L[ℝ] ℂ :=
  ((innerSL ℂ (UnitAddTorus.mFourierBasis k : HC)).restrictScalars ℝ).comp
    ((coord r).compLpL 2 Haar4)

private theorem fcRead_apply (r : FibreIndex) (k : Fin 4 → ℤ) (f : H12) :
    fcRead r k f = UnitAddTorus.mFourierCoeff (fun z : Torus4 => ((f z).ofLp r : ℂ)) k := by
  change inner ℂ (UnitAddTorus.mFourierBasis k : HC) ((coord r).compLp f) = _
  rw [← UnitAddTorus.mFourierBasis.repr_apply_apply,
    UnitAddTorus.mFourierBasis_repr]
  unfold UnitAddTorus.mFourierCoeff
  apply integral_congr_ae
  filter_upwards [(coord r).coeFn_compLp f] with z hz
  rw [hz]
  rfl

private def proj1 (j : FirstSlots) : W1 →L[ℝ] H12 :=
  PiLp.proj (𝕜 := ℝ) 2 (fun _ : FirstSlots => H12) j
private def proj2 (j : SecondSlots) : W2 →L[ℝ] H12 :=
  PiLp.proj (𝕜 := ℝ) 2 (fun _ : SecondSlots => H12) j
private def frequency (j : Fin 4) (k : Fin 4 → ℤ) : ℂ := Complex.I * (k j : ℂ)

private def firstConstraint (r : FibreIndex) (j : Fin 4) (k : Fin 4 → ℤ) : W1 →L[ℝ] ℂ :=
  (fcRead r k).comp (proj1 (some j)) - frequency j k • (fcRead r k).comp (proj1 none)
private def secondConstraint0 (r : FibreIndex) (i : Fin 4) (k : Fin 4 → ℤ) : W2 →L[ℝ] ℂ :=
  (fcRead r k).comp (proj2 (some (i,none))) - frequency i k • (fcRead r k).comp (proj2 none)
private def secondConstraint1 (r : FibreIndex) (i j : Fin 4) (k : Fin 4 → ℤ) : W2 →L[ℝ] ℂ :=
  (fcRead r k).comp (proj2 (some (i,some j))) - frequency j k • (fcRead r k).comp (proj2 (some (i,none)))

private def graph1 : Submodule ℝ W1 := ⨅ r, ⨅ j, ⨅ k, (firstConstraint r j k).ker
private def graph2 : Submodule ℝ W2 :=
  (⨅ r, ⨅ i, ⨅ k, (secondConstraint0 r i k).ker) ⊓
    (⨅ r, ⨅ i, ⨅ j, ⨅ k, (secondConstraint1 r i j k).ker)

private theorem graph1_closed : IsClosed (graph1 : Set W1) := by
  simp only [graph1,Submodule.coe_iInf]
  exact isClosed_iInter fun r => isClosed_iInter fun j => isClosed_iInter fun k =>
    (firstConstraint r j k).isClosed_ker
private theorem graph2_closed : IsClosed (graph2 : Set W2) := by
  simp only [graph2,Submodule.coe_inf,Submodule.coe_iInf]
  exact (isClosed_iInter fun r => isClosed_iInter fun i => isClosed_iInter fun k =>
    (secondConstraint0 r i k).isClosed_ker).inter
      (isClosed_iInter fun r => isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_iInter fun k => (secondConstraint1 r i j k).isClosed_ker)

private theorem graph1_mem (u : W1) : u ∈ graph1 ↔
    ∀ (r : FibreIndex) (j : Fin 4) (k : Fin 4 → ℤ),
      fcRead r k (u.ofLp (some j)) = frequency j k * fcRead r k (u.ofLp none) := by
  simp only [graph1,Submodule.mem_iInf,LinearMap.mem_ker]
  change (∀ r j k, fcRead r k (u.ofLp (some j)) - frequency j k * fcRead r k (u.ofLp none) = 0) ↔ _
  simp only [sub_eq_zero]


private theorem graph2_mem (u : W2) : u ∈ graph2 ↔
    (∀ (r : FibreIndex) (i : Fin 4) (k : Fin 4 → ℤ),
      fcRead r k (u.ofLp (some (i,none))) = frequency i k * fcRead r k (u.ofLp none)) ∧
    (∀ (r : FibreIndex) (i j : Fin 4) (k : Fin 4 → ℤ),
      fcRead r k (u.ofLp (some (i,some j))) = frequency j k * fcRead r k (u.ofLp (some (i,none)))) := by
  simp only [graph2,Submodule.mem_inf,Submodule.mem_iInf,LinearMap.mem_ker]
  change ((∀ r i k, fcRead r k (u.ofLp (some (i,none))) - frequency i k * fcRead r k (u.ofLp none) = 0) ∧
    (∀ r i j k, fcRead r k (u.ofLp (some (i,some j))) - frequency j k * fcRead r k (u.ofLp (some (i,none))) = 0)) ↔ _
  simp only [sub_eq_zero]


private def read0 : graph1 →L[ℝ] H12 := (proj1 none).comp graph1.subtypeL

private theorem fcRead_separates (f : H12) (h : ∀ r k, fcRead r k f = 0) : f = 0 := by
  have hcoord (r : FibreIndex) : (coord r).compLp f = 0 := by
    apply UnitAddTorus.mFourierBasis.repr.injective
    ext k
    have hk := h r k
    change inner ℂ (UnitAddTorus.mFourierBasis k : HC) ((coord r).compLp f) = 0 at hk
    rw [UnitAddTorus.mFourierBasis.repr_apply_apply,map_zero]
    simp only [lp.coeFn_zero,Pi.zero_apply]
    change inner ℂ (UnitAddTorus.mFourierBasis k : HC) ((coord r).compLp f) = 0
    exact hk
  have hae (r : FibreIndex) : ∀ᵐ z ∂Haar4, coord r (f z) = 0 := by
    have he := (Lp.eq_zero_iff_ae_eq_zero.mp (hcoord r))
    filter_upwards [(coord r).coeFn_compLp f,he] with z hz hzero
    exact hz.symm.trans hzero
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  have hall := (ae_all_iff.mpr hae)
  filter_upwards [hall] with z hz
  change f z = 0
  apply WithLp.ofLp_injective 2
  funext r
  have hr := hz r
  change ((f z).ofLp r : ℂ) = 0 at hr
  change (f z).ofLp r = 0
  exact_mod_cast hr

private theorem read0_injective : Function.Injective read0 := by
  intro u v huv
  change u.1.ofLp none = v.1.ofLp none at huv
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  funext j
  cases j with
  | none => exact huv
  | some i =>
    apply sub_eq_zero.mp
    apply fcRead_separates
    intro r k
    rw [map_sub,(graph1_mem u.1).mp u.2 r i k,(graph1_mem v.1).mp v.2 r i k,huv,sub_self]

private def lowerSlots : W2 →L[ℝ] W1 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : FirstSlots => H12)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun j : FirstSlots => match j with
      | none => proj2 none
      | some i => proj2 (some (i,none))))

private theorem lowerSlots_mem (u : graph2) : lowerSlots u.1 ∈ graph1 := by
  apply (graph1_mem _).mpr
  intro r j k
  exact ((graph2_mem u.1).mp u.2).1 r j k

private def lower21 : graph2 →L[ℝ] graph1 :=
  ((lowerSlots.comp graph2.subtypeL).codRestrict graph1 lowerSlots_mem)

private theorem lower21_values (u : graph2) :
    read0 (lower21 u) = u.1.ofLp none ∧
      ∀ j : Fin 4, (lower21 u).1.ofLp (some j) = u.1.ofLp (some (j,none)) := by
  exact ⟨rfl,fun j => rfl⟩
end FourierGraphs

private theorem actual_compact_cutoff {U K : Set E4}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ θ : E4 → ℝ, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ U ∧
      (∀ x, θ x ∈ Icc (0 : ℝ) 1) ∧ K ⊆ interior {x | θ x = 1} := by
  obtain ⟨V,hV,hKV,hVU,hcV⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨O,hO,hVO,hOU,hcO⟩ := exists_open_between_and_isCompact_closure hcV hU hVU
  obtain ⟨θ,hθ,hrange,hsupp,hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hO hcV.isClosed hVO
  have hts : tsupport θ = closure O := congrArg closure hsupp
  refine ⟨θ,hθ,?_,?_,fun x => hrange (Set.mem_range_self x),?_⟩
  · rw [HasCompactSupport,hts]
    exact hcO
  · rw [hts]
    exact hOU
  · apply hKV.trans
    apply interior_maximal _ hV
    intro x hx
    exact (hone x).mp (subset_closure hx)


private def period : ℝ := 2 * Real.pi
private theorem period_pos : 0 < period := mul_pos (by norm_num) Real.pi_pos
private def lattice (n : Fin 4 → ℤ) : E4 := WithLp.toLp 2 (fun j => period * (n j : ℝ))
private theorem lattice_add (m n : Fin 4 → ℤ) : lattice (m+n) = lattice m + lattice n := by
  apply WithLp.ofLp_injective 2
  funext j
  change period * ((m j + n j : ℤ) : ℝ) = period * (m j : ℝ) + period * (n j : ℝ)
  push_cast
  ring
private theorem lattice_zero : lattice 0 = 0 := by
  apply WithLp.ofLp_injective 2
  funext j
  simp [lattice,PiLp.zero_apply]

private theorem cutoff_smul_contDiff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E4} {θ : E4 → ℝ} {f : E4 → F}
    (hU : IsOpen U) (hθ : ContDiff ℝ ∞ θ) (hs : tsupport θ ⊆ U)
    (hf : ContDiffOn ℝ ∞ f U) : ContDiff ℝ ∞ (fun x => θ x • f x) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ U
  · exact hθ.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds hx))
  · have hxt : x ∈ (tsupport θ)ᶜ := fun h => hx (hs h)
    have heq : (fun y => θ y • f y) =ᶠ[𝓝 x] (fun _ => (0 : F)) := by
      filter_upwards [(isClosed_tsupport θ).isOpen_compl.mem_nhds hxt] with y hy
      simp only [image_eq_zero_of_notMem_tsupport hy,zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq heq

private def periodize {F : Type*} [NormedAddCommGroup F] (f : E4 → F) (x : E4) : F :=
  ∑' n : Fin 4 → ℤ, f (x + lattice n)

private theorem periodize_local_finite {F : Type*} [NormedAddCommGroup F]
    {f : E4 → F} (hc : HasCompactSupport f) (x : E4) :
    ∃ s : Finset (Fin 4 → ℤ), ∀ y ∈ Metric.ball x 1, ∀ n ∉ s, f (y+lattice n) = 0 := by
  classical
  obtain ⟨M,hM⟩ := hc.isCompact.isBounded.exists_norm_le
  obtain ⟨R,hR⟩ := exists_nat_gt ((M+‖x‖+1)/period)
  have hR' : M+‖x‖+1 < period*(R : ℝ) := by
    have hh := (div_lt_iff₀ period_pos).mp hR
    simpa only [mul_comm] using hh
  refine ⟨Fintype.piFinset (fun _ : Fin 4 => Finset.Icc (-(R : ℤ)) (R : ℤ)),?_⟩
  intro y hy n hn
  by_contra hf0
  have hfn : y+lattice n ∈ tsupport f := subset_tsupport f hf0
  have hyn : ‖y‖ < ‖x‖+1 := by
    have hdist : ‖y-x‖ < 1 := Metric.mem_ball.mp hy
    have htriangle := norm_add_le (y-x) x
    rw [sub_add_cancel] at htriangle
    linarith
  have htn : ‖lattice n‖ ≤ M+‖y‖ := by
    have he : lattice n = (y+lattice n)-y := by abel
    rw [he]
    exact (norm_sub_le _ _).trans (add_le_add (hM _ hfn) le_rfl)
  apply hn
  apply Fintype.mem_piFinset.mpr
  intro j
  have hj := PiLp.norm_apply_le (lattice n) j
  change |period*(n j : ℝ)| ≤ ‖lattice n‖ at hj
  rw [abs_mul,abs_of_pos period_pos] at hj
  have hh : period*|(n j : ℝ)| < period*(R : ℝ) := by linarith
  have hnj : |(n j : ℝ)| < (R : ℝ) := by nlinarith [period_pos]
  have hbounds := abs_le.mp hnj.le
  apply Finset.mem_Icc.mpr
  constructor
  · exact_mod_cast hbounds.1
  · exact_mod_cast hbounds.2

private theorem periodize_contDiff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E4 → F} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ContDiff ℝ ∞ (periodize f) := by
  classical
  apply contDiff_iff_contDiffAt.mpr
  intro x
  obtain ⟨s,hs⟩ := periodize_local_finite hc x
  have he : periodize f =ᶠ[𝓝 x] (fun y => ∑ n ∈ s, f (y+lattice n)) := by
    filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1)] with y hy
    exact tsum_eq_sum (hs y hy)
  apply ContDiffAt.congr_of_eventuallyEq _ he
  exact ContDiffAt.sum (fun n _ => (hf.comp (contDiff_id.add contDiff_const)).contDiffAt)

private theorem periodize_periodic {F : Type*} [NormedAddCommGroup F] (f : E4 → F)
    (m : Fin 4 → ℤ) (x : E4) : periodize f (x+lattice m) = periodize f x := by
  classical
  dsimp only [periodize]
  calc
    (∑' n : Fin 4 → ℤ, f (x+lattice m+lattice n)) =
        ∑' n : Fin 4 → ℤ, f (x+lattice (m+n)) := by
          congr 1
          funext n
          rw [lattice_add,add_assoc]
    _ = _ := (Equiv.addLeft m).tsum_eq (fun n => f (x+lattice n))

private def openBox : Set E4 := {x | ∀ j : Fin 4, x.ofLp j ∈ Ioo (-Real.pi) Real.pi}
private def closedBox : Set E4 := {x | ∀ j : Fin 4, x.ofLp j ∈ Icc (-Real.pi) Real.pi}

private theorem shifted_cell_unique (x : E4) (n m : Fin 4 → ℤ)
    (hn : x+lattice n ∈ openBox) (hm : x+lattice m ∈ openBox) : n = m := by
  funext j
  have ha := hn j
  have hb := hm j
  change -Real.pi < x.ofLp j + period*(n j : ℝ) ∧ x.ofLp j + period*(n j : ℝ) < Real.pi at ha
  change -Real.pi < x.ofLp j + period*(m j : ℝ) ∧ x.ofLp j + period*(m j : ℝ) < Real.pi at hb
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hz : n j + 1 ≤ m j := by omega
    have hr : (n j : ℝ)+1 ≤ (m j : ℝ) := by exact_mod_cast hz
    have hp := mul_le_mul_of_nonneg_left hr period_pos.le
    dsimp only [period] at *
    nlinarith [ha.1,ha.2,hb.1,hb.2]
  · have hz : m j + 1 ≤ n j := by omega
    have hr : (m j : ℝ)+1 ≤ (n j : ℝ) := by exact_mod_cast hz
    have hp := mul_le_mul_of_nonneg_left hr period_pos.le
    dsimp only [period] at *
    nlinarith [ha.1,ha.2,hb.1,hb.2]

private theorem closed_cell_shift_zero (x : E4) (n : Fin 4 → ℤ)
    (hx : x ∈ closedBox) (hn : x+lattice n ∈ openBox) : n = 0 := by
  funext j
  have ha := hx j
  have hb := hn j
  change -Real.pi ≤ x.ofLp j ∧ x.ofLp j ≤ Real.pi at ha
  change -Real.pi < x.ofLp j + period*(n j : ℝ) ∧ x.ofLp j + period*(n j : ℝ) < Real.pi at hb
  change n j = 0
  by_contra hne
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hz : n j ≤ -1 := by omega
    have hr : (n j : ℝ) ≤ -1 := by exact_mod_cast hz
    have hp := mul_le_mul_of_nonneg_left hr period_pos.le
    dsimp only [period] at *
    nlinarith [ha.2,hb.1]
  · have hz : 1 ≤ n j := by omega
    have hr : (1 : ℝ) ≤ (n j : ℝ) := by exact_mod_cast hz
    have hp := mul_le_mul_of_nonneg_left hr period_pos.le
    dsimp only [period] at *
    nlinarith [ha.1,hb.2]

private theorem periodize_closedBox {F : Type*} [NormedAddCommGroup F] {f : E4 → F}
    (hs : Function.support f ⊆ openBox) {x : E4} (hx : x ∈ closedBox) : periodize f x = f x := by
  classical
  have hz (n : Fin 4 → ℤ) (hn : n ≠ 0) : f (x+lattice n) = 0 := by
    by_contra h
    exact hn (closed_cell_shift_zero x n hx (hs h))
  simpa only [periodize,lattice_zero,add_zero] using (tsum_eq_single 0 hz)

private theorem periodize_norm_le {F : Type*} [NormedAddCommGroup F] {f : E4 → F}
    (hs : Function.support f ⊆ openBox) {ε : ℝ} (hε : 0 ≤ ε)
    (hb : ∀ x, ‖f x‖ ≤ ε) (x : E4) : ‖periodize f x‖ ≤ ε := by
  classical
  by_cases he : ∃ n : Fin 4 → ℤ, f (x+lattice n) ≠ 0
  · obtain ⟨n0,hn0⟩ := he
    have hz (n : Fin 4 → ℤ) (hne : n ≠ n0) : f (x+lattice n) = 0 := by
      by_contra h
      exact hne (shifted_cell_unique x n n0 (hs h) (hs hn0))
    rw [periodize,tsum_eq_single n0 hz]
    exact hb _
  · have hz : ∀ n : Fin 4 → ℤ, f (x+lattice n) = 0 := by
      intro n
      by_contra h
      exact he ⟨n,h⟩
    simp only [periodize,hz,tsum_zero,norm_zero]
    exact hε

private abbrev Gram4 := Matrix (Fin 4) (Fin 4) ℝ
private abbrev End12 := C12 →L[ℝ] C12
private def pair3 (q : Fin 3) : Fin 6 := Fin.castLE (by decide : 3 ≤ 6) q
private def rawCoefficient (g : Gram4) (r j i : Fin 4) : ℝ :=
  Fin.cases (-(g⁻¹ j i)) (fun q : Fin 3 =>
    ∑ k : Fin 6, ((if k = pair3 q then 1 else 0) +
      FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient g (pair3 q) k) *
      ((if j = ASDGeometry.pairFirst k ∧ i = ASDGeometry.pairSecond k then 1 else 0) -
       (if j = ASDGeometry.pairSecond k ∧ i = ASDGeometry.pairFirst k then 1 else 0))) r
private def principalCoefficient (g : Gram4) (j : Fin 4) : End12 :=
  Matrix.toEuclideanCLM (n := FibreIndex) (𝕜 := ℝ)
    (fun r s => if r.1 = s.1 then
      Fin.cases (-1 : ℝ) (fun _ : Fin 3 => 1) r.2 * rawCoefficient g r.2 j s.2 else 0)
private def matrixRead : Matrix FibreIndex FibreIndex ℝ →L[ℝ] End12 :=
  Matrix.toEuclideanCLM.toAlgEquiv.toLinearEquiv.toLinearMap.toContinuousLinearMap
private theorem matrixRead_apply (m : Matrix FibreIndex FibreIndex ℝ) :
    matrixRead m = Matrix.toEuclideanCLM (n := FibreIndex) (𝕜 := ℝ) m := rfl

private theorem smooth_det {V : Set E4} {g : E4 → Gram4}
    (hg : ContDiffOn ℝ ∞ g V) : ContDiffOn ℝ ∞ (fun x => (g x).det) V := by
  simp_rw [Matrix.det_apply]
  apply ContDiffOn.sum
  intro σ _
  apply ContDiffOn.const_smul
  apply contDiffOn_prod
  intro i _
  exact (contDiffOn_pi.mp (contDiffOn_pi.mp hg (σ i))) i

private theorem smooth_adjugate {V : Set E4} {g : E4 → Gram4}
    (hg : ContDiffOn ℝ ∞ g V) : ContDiffOn ℝ ∞ (fun x => (g x).adjugate) V := by
  apply contDiffOn_pi.mpr
  intro i
  apply contDiffOn_pi.mpr
  intro j
  simp_rw [Matrix.adjugate_apply]
  apply smooth_det (g := fun x => (g x).updateRow j (Pi.single i (1 : ℝ)))
  apply contDiffOn_pi.mpr
  intro r
  apply contDiffOn_pi.mpr
  intro s
  by_cases h : r = j
  · subst r
    simp only [Matrix.updateRow_self]
    exact contDiffOn_const
  · simpa only [Matrix.updateRow_ne h] using (contDiffOn_pi.mp (contDiffOn_pi.mp hg r) s)

private theorem smooth_inverse {V : Set E4} {g : E4 → Gram4}
    (hg : ContDiffOn ℝ ∞ g V) (hpos : ∀ x ∈ V, (g x).PosDef) :
    ContDiffOn ℝ ∞ (fun x => (g x)⁻¹) V := by
  simp_rw [Matrix.inv_def, Ring.inverse_eq_inv]
  exact ((smooth_det hg).inv (fun x hx => (hpos x hx).det_pos.ne')).smul (smooth_adjugate hg)

private theorem smooth_hodge {V : Set E4} {g : E4 → Gram4}
    (hg : ContDiffOn ℝ ∞ g V) (hpos : ∀ x ∈ V, (g x).PosDef) (i j : Fin 6) :
    ContDiffOn ℝ ∞ (fun x =>
      FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient (g x) i j) V := by
  simp_rw [FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient_exact.1]
  apply ((smooth_det hg).sqrt (fun x hx => (hpos x hx).det_pos.ne')).mul
  apply ContDiffOn.sum
  intro k _
  apply ContDiffOn.sum
  intro l _
  exact (((contDiffOn_pi.mp (contDiffOn_pi.mp (smooth_inverse hg hpos) _) _).mul
    (contDiffOn_pi.mp (contDiffOn_pi.mp (smooth_inverse hg hpos) _) _))).mul contDiffOn_const

private theorem smooth_principal {V : Set E4} {g : E4 → Gram4}
    (hg : ContDiffOn ℝ ∞ g V) (hpos : ∀ x ∈ V, (g x).PosDef) (j : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => principalCoefficient (g x) j) V := by
  apply matrixRead.contDiff.contDiffOn.comp _ (fun _ _ => Set.mem_univ _)
  apply contDiffOn_pi.mpr
  intro r
  apply contDiffOn_pi.mpr
  intro s
  change ContDiffOn ℝ ∞ (fun x => if r.1 = s.1 then
    Fin.cases (-1 : ℝ) (fun _ : Fin 3 => 1) r.2 * rawCoefficient (g x) r.2 j s.2 else 0) V
  by_cases h : r.1 = s.1
  · simp only [if_pos h]
    apply contDiffOn_const.mul
    dsimp only [rawCoefficient]
    refine Fin.cases ?_ (fun q => ?_) r.2
    · exact (contDiffOn_pi.mp (contDiffOn_pi.mp (smooth_inverse hg hpos) _) _).neg
    · simp only [Fin.cases_succ]
      apply ContDiffOn.sum
      intro k _
      exact (contDiffOn_const.add (smooth_hodge hg hpos _ _)).mul contDiffOn_const
  · simpa only [if_neg h] using (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : E4 => (0 : ℝ)) V)

private theorem principal_continuous_at_one (j : Fin 4) :
    ContinuousAt (fun g : Gram4 => principalCoefficient g j) 1 := by
  apply matrixRead.continuous.continuousAt.comp
  apply continuousAt_pi.mpr
  intro r
  apply continuousAt_pi.mpr
  intro s
  by_cases h : r.1 = s.1
  · simp only [if_pos h]
    apply continuousAt_const.mul
    dsimp only [rawCoefficient]
    refine Fin.cases ?_ (fun q => ?_) r.2
    · have hInvReal : ContinuousAt (Ring.inverse : ℝ → ℝ) (1 : ℝ) := by
        rw [Ring.inverse_eq_inv']
        exact continuousAt_inv₀ one_ne_zero
      have hInv : ContinuousAt (Inv.inv : Gram4 → Gram4) (1 : Gram4) :=
        continuousAt_matrix_inv (1 : Gram4) (by simpa only [Matrix.det_one] using hInvReal)
      exact ((continuous_id.matrix_elem j s.2).continuousAt.comp hInv).neg
    · simp only [Fin.cases_succ]
      apply tendsto_finsetSum Finset.univ
      intro k _
      have he : Continuous (fun H : Matrix (Fin 6) (Fin 6) ℝ => H (pair3 q) k) :=
        continuous_id.matrix_elem _ _
      exact (continuousAt_const.add (he.continuousAt.comp
        FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient_exact.2.2)).mul continuousAt_const

  · simpa only [if_neg h] using (continuousAt_const : ContinuousAt (fun _ : Gram4 => (0 : ℝ)) 1)

private theorem principal_small_near_one :
    ∃ δ > 0, ∀ g : Gram4, ‖g - 1‖ < δ →
      ∀ j : Fin 4, ‖principalCoefficient g j - principalCoefficient 1 j‖ ≤ (1 / 16 : ℝ) := by
  have hall : ∀ᶠ g : Gram4 in 𝓝 1, ∀ j : Fin 4,
      ‖principalCoefficient g j - principalCoefficient 1 j‖ ≤ (1 / 16 : ℝ) := by
    simp only [Filter.eventually_all]
    intro j
    have h := Metric.tendsto_nhds.mp (principal_continuous_at_one j) (1 / 16) (by norm_num)
    filter_upwards [h] with g hg
    simpa only [dist_eq_norm] using hg.le
  obtain ⟨δ, hδ, hδb⟩ := Metric.mem_nhds_iff.mp hall
  exact ⟨δ,hδ,fun g hg => hδb (by simpa only [Metric.mem_ball, dist_eq_norm] using hg)⟩

private def covariantCoefficient (κ : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (Γ : E4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (Aref : E4 → Fin 3 → Fin 4 → ℝ)
    (j : Fin 4) (x : E4) : End12 :=
  matrixRead (fun r s =>
    (if r.2 = s.2 then ∑ c : Fin 3, κ r.1 c s.1 * Aref x c j else 0) -
    (if r.1 = s.1 then Γ x j r.2 s.2 else 0))
private def lowerCoefficient (κ : Fin 3 → Fin 3 → Fin 3 → ℝ) (g : E4 → Gram4)
    (Γ : E4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (Aref : E4 → Fin 3 → Fin 4 → ℝ)
    (φ : E4 → ℝ) (x : E4) : End12 :=
  ∑ j : Fin 4, (principalCoefficient (g x) j).comp
    (covariantCoefficient κ Γ Aref j x +
      (fderiv ℝ φ x (EuclideanSpace.single j 1) / φ x) • ContinuousLinearMap.id ℝ C12)

private theorem smooth_covariant {V : Set E4} (κ : Fin 3 → Fin 3 → Fin 3 → ℝ)
    {Γ : E4 → Fin 4 → Fin 4 → Fin 4 → ℝ} {Aref : E4 → Fin 3 → Fin 4 → ℝ}
    (hΓ : ContDiffOn ℝ ∞ Γ V) (hA : ContDiffOn ℝ ∞ Aref V) (j : Fin 4) :
    ContDiffOn ℝ ∞ (covariantCoefficient κ Γ Aref j) V := by
  apply matrixRead.contDiff.contDiffOn.comp _ (fun _ _ => Set.mem_univ _)
  apply contDiffOn_pi.mpr
  intro r
  apply contDiffOn_pi.mpr
  intro s
  apply ContDiffOn.sub
  · by_cases h : r.2 = s.2
    · simp only [if_pos h]
      apply ContDiffOn.sum
      intro c _
      exact contDiffOn_const.mul (contDiffOn_pi.mp (contDiffOn_pi.mp hA c) j)
    · simpa only [if_neg h] using (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : E4 => (0 : ℝ)) V)
  · by_cases h : r.1 = s.1
    · simpa only [if_pos h] using
        (contDiffOn_pi.mp (contDiffOn_pi.mp (contDiffOn_pi.mp hΓ j) r.2) s.2)
    · simpa only [if_neg h] using (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : E4 => (0 : ℝ)) V)

private theorem smooth_lower {V : Set E4} (hV : IsOpen V)
    (κ : Fin 3 → Fin 3 → Fin 3 → ℝ) {g : E4 → Gram4}
    {Γ : E4 → Fin 4 → Fin 4 → Fin 4 → ℝ} {Aref : E4 → Fin 3 → Fin 4 → ℝ}
    {φ : E4 → ℝ} (hg : ContDiffOn ℝ ∞ g V) (hΓ : ContDiffOn ℝ ∞ Γ V)
    (hA : ContDiffOn ℝ ∞ Aref V) (hφ : ContDiffOn ℝ ∞ φ V)
    (hpos : ∀ x ∈ V, (g x).PosDef) (hφpos : ∀ x ∈ V, 0 < φ x) :
    ContDiffOn ℝ ∞ (lowerCoefficient κ g Γ Aref φ) V := by
  apply ContDiffOn.sum
  intro j _
  apply (smooth_principal hg hpos j).clm_comp
  apply (smooth_covariant κ hΓ hA j).add
  have hd : ContDiffOn ℝ ∞ (fun x => fderiv ℝ φ x (EuclideanSpace.single j 1) / φ x) V :=
    ((hφ.fderiv_of_isOpen hV (by simp)).clm_apply contDiffOn_const).div hφ
      (fun x hx => (hφpos x hx).ne')
  exact hd.smul (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : E4 => ContinuousLinearMap.id ℝ C12) V)

private theorem cutoff_tsupport {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (θ : E4 → ℝ) (f : E4 → F) : tsupport (fun x => θ x • f x) ⊆ tsupport θ := by
  apply closure_minimal _ (isClosed_tsupport θ)
  intro x hx
  apply subset_tsupport θ
  intro hz
  exact hx (by simp only [hz,zero_smul])

private theorem cutoff_compact {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {θ : E4 → ℝ} (hθ : HasCompactSupport θ) (f : E4 → F) :
    HasCompactSupport (fun x => θ x • f x) :=
  hθ.of_isClosed_subset (isClosed_tsupport _) (cutoff_tsupport θ f)

set_option maxHeartbeats 300000 in
private theorem coefficient_stage (κ : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    ∃ δ > 0, ∀ (U K : Set E4) (g : E4 → Gram4)
      (Γ : E4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
      (Aref : E4 → Fin 3 → Fin 4 → ℝ) (φ : E4 → ℝ),
    IsOpen U → IsCompact K → K ⊆ U → U ⊆ openBox →
    ContDiffOn ℝ ∞ g U → ContDiffOn ℝ ∞ Γ U →
    ContDiffOn ℝ ∞ Aref U → ContDiffOn ℝ ∞ φ U →
    (∀ x ∈ U, (g x).PosDef ∧ ‖g x - 1‖ < δ ∧ 0 < φ x) →
    ∃ θ : E4 → ℝ, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ U ∧
      (∀ x, θ x ∈ Icc (0 : ℝ) 1) ∧ K ⊆ interior {x : E4 | θ x = 1} ∧
    ∃ (Aper : Fin 4 → E4 → End12) (Bper : E4 → End12),
      (∀ j, ContDiff ℝ ∞ (Aper j)) ∧ ContDiff ℝ ∞ Bper ∧
      (∀ (n : Fin 4 → ℤ) x,
        (∀ j, Aper j (x + lattice n) = Aper j x) ∧ Bper (x + lattice n) = Bper x) ∧
      (∀ x ∈ closedBox, (∀ j, Aper j x = principalCoefficient 1 j +
        θ x • (principalCoefficient (g x) j - principalCoefficient 1 j)) ∧
        Bper x = θ x • lowerCoefficient κ g Γ Aref φ x) ∧
      (∀ j x, ‖Aper j x - principalCoefficient 1 j‖ ≤ (1 / 16 : ℝ)) := by
  obtain ⟨δ,hδ,hδb⟩ := principal_small_near_one
  refine ⟨δ,hδ,?_⟩
  intro U K g Γ Aref φ hU hK hKU hUb hg hΓ hA hφ hdata
  let Aphys := fun j x => principalCoefficient (g x) j
  let a0 := principalCoefficient 1
  let lower := lowerCoefficient κ g Γ Aref φ
  obtain ⟨θ,hθ,hθc,hθs,hθ01,hθ1⟩ := actual_compact_cutoff hU hK hKU
  refine ⟨θ,hθ,hθc,hθs,hθ01,hθ1,?_⟩
  let F (j : Fin 4) (x : E4) : End12 := θ x • (Aphys j x - a0 j)
  let G (x : E4) : End12 := θ x • lower x
  run_tac liftM (recordBoundary "COEFFICIENT_STAGE_CUTOFF")
  have hAf (j : Fin 4) : ContDiffOn ℝ ∞ (Aphys j) U :=
    smooth_principal hg (fun x hx => (hdata x hx).1) j
  run_tac liftM (recordBoundary "SMOOTH_PRINCIPAL")
  have hLf : ContDiffOn ℝ ∞ lower U :=
    smooth_lower hU κ hg hΓ hA hφ (fun x hx => (hdata x hx).1)
      (fun x hx => (hdata x hx).2.2)
  run_tac liftM (recordBoundary "SMOOTH_LOWER")
  have hFs (j : Fin 4) : ContDiff ℝ ∞ (F j) :=
    cutoff_smul_contDiff hU hθ hθs ((hAf j).sub contDiffOn_const)
  run_tac liftM (recordBoundary "SMOOTH_CUTOFF_PRINCIPAL")
  have hGs : ContDiff ℝ ∞ G := cutoff_smul_contDiff hU hθ hθs hLf
  run_tac liftM (recordBoundary "SMOOTH_CUTOFF_LOWER")
  have hFc (j : Fin 4) : HasCompactSupport (F j) :=
    cutoff_compact hθc (fun x => Aphys j x - a0 j)
  have hGc : HasCompactSupport G := cutoff_compact hθc lower
  have hFu (j : Fin 4) : tsupport (F j) ⊆ openBox :=
    (cutoff_tsupport θ (fun x => Aphys j x - a0 j) |>.trans hθs).trans hUb
  have hGu : tsupport G ⊆ openBox := (cutoff_tsupport θ lower |>.trans hθs).trans hUb
  run_tac liftM (recordBoundary "SUPPORT_LOWER")
  have hFn (j : Fin 4) (x : E4) : ‖F j x‖ ≤ (1 / 16 : ℝ) := by
    by_cases hx : x ∈ U
    · have hb := hδb (g x) (hdata x hx).2.1 j
      change ‖θ x • (principalCoefficient (g x) j - principalCoefficient 1 j)‖ ≤ _
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hθ01 x).1]
      exact (mul_le_mul_of_nonneg_right (hθ01 x).2 (norm_nonneg _)).trans (by simpa using hb)
    · have hz : θ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hθs h))
      change ‖θ x • (Aphys j x - a0 j)‖ ≤ _
      rw [norm_smul,hz,Real.norm_eq_abs,abs_zero,zero_mul]
      norm_num
  run_tac liftM (recordBoundary "COEFFICIENT_STAGE_BOUNDS")
  let Aper (j : Fin 4) (x : E4) : End12 := a0 j + periodize (F j) x
  let Bper : E4 → End12 := periodize G
  refine ⟨Aper,Bper,?_,periodize_contDiff hGs hGc,?_,?_,?_⟩
  · intro j
    exact contDiff_const.add (periodize_contDiff (hFs j) (hFc j))
  · intro n x
    constructor
    · intro j
      exact congrArg (fun v => a0 j + v) (periodize_periodic (F j) n x)
    · exact periodize_periodic G n x
  · intro x hx
    constructor
    · intro j
      exact congrArg (fun v => a0 j + v) (periodize_closedBox ((subset_tsupport (F j)).trans (hFu j)) hx)
    · exact periodize_closedBox ((subset_tsupport G).trans hGu) hx
  · intro j x
    change ‖a0 j + periodize (F j) x - a0 j‖ ≤ _
    rw [add_sub_cancel_left]
    exact periodize_norm_le ((subset_tsupport (F j)).trans (hFu j)) (by norm_num) (hFn j) x



section RealFourierProjection
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
private def scalarCoeff (k : Fin 4 → ℤ) : HC →L[ℝ] ℂ :=
  (innerSL ℂ (UnitAddTorus.mFourierBasis k : HC)).restrictScalars ℝ
private theorem scalarCoeff_apply (k : Fin 4 → ℤ) (f : HC) :
    scalarCoeff k f = UnitAddTorus.mFourierCoeff f k := by
  exact (UnitAddTorus.mFourierBasis.repr_apply_apply f k).symm.trans
    (UnitAddTorus.mFourierBasis_repr f k)
private def scalarConj : HC →L[ℝ] HC := Complex.conjCLE.toContinuousLinearMap.compLpL 2 Haar4
private def scalarReal : HC →L[ℝ] HC := (Complex.ofRealCLM.comp Complex.reCLM).compLpL 2 Haar4
private theorem scalarCoeff_conj (k : Fin 4 → ℤ) (f : HC) :
    scalarCoeff k (scalarConj f) = (starRingEnd ℂ) (scalarCoeff (-k) f) := by
  rw [scalarCoeff_apply,scalarCoeff_apply]
  unfold UnitAddTorus.mFourierCoeff
  calc
    _ = ∫ z : Torus4, (starRingEnd ℂ) (UnitAddTorus.mFourier (-(-k)) z * f z) ∂Haar4 := by
      apply integral_congr_ae
      filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLp f] with z hz
      change UnitAddTorus.mFourier (-k) z *
        (Complex.conjCLE.toContinuousLinearMap.compLp f) z =
        (starRingEnd ℂ) (UnitAddTorus.mFourier (-(-k)) z * f z)
      rw [hz]
      simp only [neg_neg,UnitAddTorus.mFourier_neg]
      change (starRingEnd ℂ) (UnitAddTorus.mFourier k z) * (starRingEnd ℂ) (f z) =
        (starRingEnd ℂ) (UnitAddTorus.mFourier k z * f z)
      exact (map_mul (starRingEnd ℂ) _ _).symm
    _ = _ := integral_conj
private theorem scalarReal_eq : scalarReal = (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ HC + scalarConj) := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [(Complex.ofRealCLM.comp Complex.reCLM).coeFn_compLp f,
    Lp.coeFn_smul (1 / 2 : ℝ) (f + scalarConj f),
    Lp.coeFn_add f (scalarConj f),Complex.conjCLE.toContinuousLinearMap.coeFn_compLp f] with z hz hs ha hc
  change ((Complex.ofRealCLM.comp Complex.reCLM).compLp f) z =
    ((1 / 2 : ℝ) • (f + scalarConj f)) z
  rw [hz,hs]
  change (Complex.ofRealCLM.comp Complex.reCLM) (f z) = (1 / 2 : ℝ) • (f + scalarConj f) z
  rw [ha]
  change (Complex.ofRealCLM.comp Complex.reCLM) (f z) =
    (1 / 2 : ℝ) • (f z + (Complex.conjCLE.toContinuousLinearMap.compLp f) z)
  rw [hc]
  apply Complex.ext <;> simp [Complex.conjCLE_apply,Complex.ofRealCLM_apply,Complex.reCLM_apply,
    Complex.smul_re,Complex.smul_im] <;> ring
private theorem scalarCoeff_real (k : Fin 4 → ℤ) (f : HC) :
    scalarCoeff k (scalarReal f) = (1 / 2 : ℝ) •
      (scalarCoeff k f + (starRingEnd ℂ) (scalarCoeff (-k) f)) := by
  rw [scalarReal_eq]
  change scalarCoeff k ((1 / 2 : ℝ) • (f + scalarConj f)) = _
  rw [map_smul,map_add,scalarCoeff_conj]
private theorem scalarConj_coord (r : FibreIndex) (f : H12) :
    scalarConj ((coord r).compLpL 2 Haar4 f) = (coord r).compLpL 2 Haar4 f := by
  apply Lp.ext
  filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLp ((coord r).compLpL 2 Haar4 f),
    (coord r).coeFn_compLp f] with z hz hc
  change Complex.conjCLE.toContinuousLinearMap.compLp ((coord r).compLpL 2 Haar4 f) z = _
  rw [hz]
  change (starRingEnd ℂ) (((coord r).compLp f) z) = ((coord r).compLp f) z
  rw [hc]
  change (starRingEnd ℂ) (((f z).ofLp r : ℝ) : ℂ) = (((f z).ofLp r : ℝ) : ℂ)
  exact Complex.conj_ofReal _
private theorem scalarCoeff_coord (r : FibreIndex) (f : H12) (k : Fin 4 → ℤ) :
    scalarCoeff k ((coord r).compLpL 2 Haar4 f) = fcRead r k f := rfl
private theorem real_coefficient_symmetry (r : FibreIndex) (f : H12) (k : Fin 4 → ℤ) :
    (starRingEnd ℂ) (fcRead r (-k) f) = fcRead r k f := by
  rw [← scalarCoeff_coord,← scalarCoeff_conj,scalarConj_coord,scalarCoeff_coord]
private def modes (R : ℕ) : Finset (Fin 4 → ℤ) :=
  Fintype.piFinset (fun _ : Fin 4 => Finset.Icc (-(R : ℤ)) (R : ℤ))
private theorem neg_mem_modes (R : ℕ) (k : Fin 4 → ℤ) : -k ∈ modes R ↔ k ∈ modes R := by
  simp only [modes,Fintype.mem_piFinset,Finset.mem_Icc,Pi.neg_apply]
  constructor <;> intro h j <;> obtain ⟨hl,hu⟩ := h j <;> constructor <;> omega

private theorem scalar_cube_projection_real (R : ℕ) (hR : 0 < R) :
    ∃ PC : HC →L[ℂ] HC,
      (∀ f k, scalarCoeff k (PC f) = if k ∈ modes R then scalarCoeff k f else 0) ∧
      FiniteDimensional ℂ PC.range ∧
      (∀ (f : HC) (g : Fin 4 → HC),
        (∀ j k, scalarCoeff k (g j) = frequency j k * scalarCoeff k f) →
        ‖f - PC f‖ ^ 2 ≤ ((R : ℝ) ^ 2)⁻¹ * ∑ j : Fin 4, ‖g j‖ ^ 2) ∧
      (∀ (r : FibreIndex) (f : H12),
        scalarReal (PC ((coord r).compLpL 2 Haar4 f)) = PC ((coord r).compLpL 2 Haar4 f)) := by
  obtain ⟨PC,_,hPC,_,_,hfin,_,htail⟩ :=
    FourTorusFourierTailFromActualDerivatives.original_four_torus_actual_fourier_cutoff_l2_tail R hR
  have hread (f : HC) (k : Fin 4 → ℤ) :
      scalarCoeff k (PC f) = if k ∈ modes R then scalarCoeff k f else 0 := by
    simpa only [scalarCoeff_apply,modes] using hPC f k
  refine ⟨PC,hread,hfin,?_,?_⟩
  · intro f g hjet
    exact htail f g (by simpa only [← scalarCoeff_apply,frequency] using hjet)
  · intro r f
    apply UnitAddTorus.mFourierBasis.repr.injective
    ext k
    simp only [UnitAddTorus.mFourierBasis_repr]
    rw [← scalarCoeff_apply,← scalarCoeff_apply]
    rw [scalarCoeff_real,hread,hread]
    simp only [neg_mem_modes]
    by_cases hk : k ∈ modes R
    · simp only [if_pos hk]
      rw [scalarCoeff_coord,scalarCoeff_coord,real_coefficient_symmetry]
      apply Complex.ext <;> simp [Complex.smul_re,Complex.smul_im] <;> ring
    · simp only [if_neg hk,map_zero,add_zero]
      exact _root_.smul_zero _

private def packReal (r : FibreIndex) : ℂ →L[ℝ] C12 :=
  (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single r (1 : ℝ))).comp Complex.reCLM
private theorem coord_packReal (r s : FibreIndex) (z : ℂ) :
    coord s (packReal r z) = if s = r then (z.re : ℂ) else 0 := by
  classical
  change (((z.re • EuclideanSpace.single r (1 : ℝ) : C12).ofLp s : ℝ) : ℂ) = _
  simp only [PiLp.smul_apply,EuclideanSpace.single_apply,smul_eq_mul]
  split_ifs with h
  · subst s
    simp
  · simp [h,Ne.symm h]
private def realProjection (PC : HC →L[ℂ] HC) : H12 →L[ℝ] H12 :=
  ∑ r : FibreIndex, ((packReal r).compLpL 2 Haar4).comp
    ((PC.restrictScalars ℝ).comp ((coord r).compLpL 2 Haar4))
private theorem realProjection_coord (PC : HC →L[ℂ] HC) (f : H12) (s : FibreIndex) :
    (coord s).compLpL 2 Haar4 (realProjection PC f) =
      scalarReal (PC ((coord s).compLpL 2 Haar4 f)) := by
  classical
  change (coord s).compLp (∑ r : FibreIndex,
    (packReal r).compLp (PC ((coord r).compLpL 2 Haar4 f))) = _
  have hterm (r : FibreIndex) :
      (coord s).compLp ((packReal r).compLp (PC ((coord r).compLpL 2 Haar4 f))) =
      if s = r then scalarReal (PC ((coord s).compLpL 2 Haar4 f)) else 0 := by
    by_cases h : s = r
    · subst r
      rw [if_pos rfl]
      apply Lp.ext
      filter_upwards [(coord s).coeFn_compLp ((packReal s).compLp (PC ((coord s).compLpL 2 Haar4 f))),
        (packReal s).coeFn_compLp (PC ((coord s).compLpL 2 Haar4 f)),
        (Complex.ofRealCLM.comp Complex.reCLM).coeFn_compLp (PC ((coord s).compLpL 2 Haar4 f))]
        with z ha hb hc
      change ((coord s).compLp ((packReal s).compLp (PC ((coord s).compLpL 2 Haar4 f)))) z =
        ((Complex.ofRealCLM.comp Complex.reCLM).compLp (PC ((coord s).compLpL 2 Haar4 f))) z
      rw [ha,hb,hc,coord_packReal,if_pos rfl]
      rfl
    · rw [if_neg h]
      apply Lp.ext
      filter_upwards [(coord s).coeFn_compLp ((packReal r).compLp (PC ((coord r).compLpL 2 Haar4 f))),
        (packReal r).coeFn_compLp (PC ((coord r).compLpL 2 Haar4 f)),
        (Lp.coeFn_zero ℂ 2 Haar4 : (0 : HC) =ᵐ[Haar4] 0)] with z ha hb hz
      change ((coord s).compLp ((packReal r).compLp (PC ((coord r).compLpL 2 Haar4 f)))) z = _
      rw [ha,hb,coord_packReal,if_neg h,hz]
      rfl
  change ((coord s).compLpL 2 Haar4) (∑ r : FibreIndex,
    (packReal r).compLp (PC ((coord r).compLpL 2 Haar4 f))) = _
  rw [map_sum]
  change (∑ r : FibreIndex, (coord s).compLp ((packReal r).compLp (PC ((coord r).compLpL 2 Haar4 f)))) = _
  simp only [hterm]
  simp

private theorem realProjection_coeff (R : ℕ) (PC : HC →L[ℂ] HC)
    (hPC : ∀ f k, scalarCoeff k (PC f) = if k ∈ modes R then scalarCoeff k f else 0)
    (hreal : ∀ (r : FibreIndex) (f : H12),
      scalarReal (PC ((coord r).compLpL 2 Haar4 f)) = PC ((coord r).compLpL 2 Haar4 f))
    (f : H12) (r : FibreIndex) (k : Fin 4 → ℤ) :
    fcRead r k (realProjection PC f) = if k ∈ modes R then fcRead r k f else 0 := by
  rw [← scalarCoeff_coord,realProjection_coord,hreal,hPC,scalarCoeff_coord]

private theorem lp_norm_sq_integral {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (f : Lp F 2 Haar4) : ‖f‖ ^ 2 = ∫ z : Torus4, ‖f z‖ ^ 2 ∂Haar4 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  congr 1
  funext z
  exact real_inner_self_eq_norm_sq _
private theorem norm_sq_coordinates (f : H12) :
    ‖f‖ ^ 2 = ∑ r : FibreIndex, ‖(coord r).compLpL 2 Haar4 f‖ ^ 2 := by
  have hpoint (r : FibreIndex) :
      (fun z : Torus4 => ‖(coord r).compLpL 2 Haar4 f z‖ ^ 2) =ᵐ[Haar4]
        fun z => ‖(f z).ofLp r‖ ^ 2 := by
    filter_upwards [(coord r).coeFn_compLp f] with z hz
    change ‖((coord r).compLp f) z‖ ^ 2 = _
    rw [hz]
    change ‖(((f z).ofLp r : ℝ) : ℂ)‖ ^ 2 = _
    rw [Complex.norm_real]
  have hint (r : FibreIndex) : Integrable (fun z : Torus4 => ‖(f z).ofLp r‖ ^ 2) Haar4 := by
    apply Integrable.congr ((Lp.memLp ((coord r).compLpL 2 Haar4 f)).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
    exact hpoint r
  rw [lp_norm_sq_integral]
  simp_rw [PiLp.norm_sq_eq_of_L2]
  rw [integral_finset_sum Finset.univ (fun r _ => hint r)]
  apply Finset.sum_congr rfl
  intro r _
  rw [lp_norm_sq_integral]
  exact integral_congr_ae (hpoint r).symm

private theorem realProjection_finite (PC : HC →L[ℂ] HC)
    (hPC : FiniteDimensional ℂ PC.range) :
    FiniteDimensional ℝ (realProjection PC).range := by
  classical
  letI : FiniteDimensional ℂ PC.range := hPC
  letI : FiniteDimensional ℝ PC.range := FiniteDimensional.trans ℝ ℂ _
  let A : H12 →L[ℝ] (FibreIndex → PC.range) := ContinuousLinearMap.pi fun r =>
    (PC.rangeRestrict.restrictScalars ℝ).comp ((coord r).compLpL 2 Haar4)
  let B : (FibreIndex → PC.range) →L[ℝ] H12 := ∑ r : FibreIndex,
    ((packReal r).compLpL 2 Haar4).comp
      ((PC.range.subtypeL.restrictScalars ℝ).comp (ContinuousLinearMap.proj r))
  have hfac : realProjection PC = B.comp A := by
    apply ContinuousLinearMap.ext
    intro f
    change (∑ r : FibreIndex, ((packReal r).compLpL 2 Haar4).comp
      ((PC.restrictScalars ℝ).comp ((coord r).compLpL 2 Haar4))) f = _
    simp only [B,_root_.sum_apply,comp_apply,ContinuousLinearMap.pi_apply,ContinuousLinearMap.proj_apply]
    rfl
  have hrange : (realProjection PC).range ≤ B.range := by
    rintro y ⟨f,rfl⟩
    exact ⟨A f,congrArg (fun T : H12 →L[ℝ] H12 => T f) hfac.symm⟩
  exact Submodule.finiteDimensional_of_le hrange

private theorem realProjection_tail (R : ℕ) (PC : HC →L[ℂ] HC)
    (hreal : ∀ (r : FibreIndex) (f : H12),
      scalarReal (PC ((coord r).compLpL 2 Haar4 f)) = PC ((coord r).compLpL 2 Haar4 f))
    (htail : ∀ (f : HC) (g : Fin 4 → HC),
      (∀ j k, scalarCoeff k (g j) = frequency j k * scalarCoeff k f) →
      ‖f - PC f‖ ^ 2 ≤ ((R : ℝ) ^ 2)⁻¹ * ∑ j : Fin 4, ‖g j‖ ^ 2)
    (f : H12) (g : Fin 4 → H12)
    (hjet : ∀ r j k, fcRead r k (g j) = frequency j k * fcRead r k f) :
    ‖f - realProjection PC f‖ ^ 2 ≤ ((R : ℝ) ^ 2)⁻¹ * ∑ j : Fin 4, ‖g j‖ ^ 2 := by
  have hcoord (r : FibreIndex) :
      (coord r).compLpL 2 Haar4 (f - realProjection PC f) =
        (coord r).compLpL 2 Haar4 f - PC ((coord r).compLpL 2 Haar4 f) := by
    rw [map_sub,realProjection_coord,hreal]
  rw [norm_sq_coordinates]
  simp_rw [hcoord]
  calc
    _ ≤ ∑ r : FibreIndex, ((R : ℝ) ^ 2)⁻¹ *
        ∑ j : Fin 4, ‖(coord r).compLpL 2 Haar4 (g j)‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro r _
      exact htail _ _ (fun j k => hjet r j k)
    _ = ((R : ℝ) ^ 2)⁻¹ * ∑ j : Fin 4, ‖g j‖ ^ 2 := by
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      exact (norm_sq_coordinates (g j)).symm

run_cmd recordBoundary "FOURIER_graph1_norm_sq_BEGIN"
set_option maxHeartbeats 300000 in
private theorem graph1_norm_sq (u : graph1) :
    ‖u‖ ^ 2 = ‖read0 u‖ ^ 2 + ∑ j : Fin 4, ‖(u : W1).ofLp (some j)‖ ^ 2 := by
  change ‖(u : W1)‖ ^ 2 = _
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_option]
  rfl
run_cmd recordBoundary "FOURIER_first_projection_tail_BEGIN"
set_option maxHeartbeats 300000 in
private theorem first_projection_tail (R : ℕ) (hR : 0 < R) (PC : HC →L[ℂ] HC)
    (hreal : ∀ (r : FibreIndex) (f : H12),
      scalarReal (PC ((coord r).compLpL 2 Haar4 f)) = PC ((coord r).compLpL 2 Haar4 f))
    (htail : ∀ (f : HC) (g : Fin 4 → HC),
      (∀ j k, scalarCoeff k (g j) = frequency j k * scalarCoeff k f) →
      ‖f - PC f‖ ^ 2 ≤ ((R : ℝ) ^ 2)⁻¹ * ∑ j : Fin 4, ‖g j‖ ^ 2) :
    ‖read0 - (realProjection PC).comp read0‖ ≤ (R : ℝ)⁻¹ := by
  have hR0 : 0 ≤ (R : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg R)
  apply ContinuousLinearMap.opNorm_le_bound _ hR0
  intro u
  change ‖read0 u - realProjection PC (read0 u)‖ ≤ (R : ℝ)⁻¹ * ‖u‖
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hR0 (norm_nonneg _))).mp
  calc
    _ ≤ ((R : ℝ) ^ 2)⁻¹ * ∑ j : Fin 4, ‖(u : W1).ofLp (some j)‖ ^ 2 :=
      realProjection_tail R PC hreal htail (read0 u) (fun j => (u : W1).ofLp (some j))
        ((graph1_mem _).mp u.property)
    _ ≤ ((R : ℝ) ^ 2)⁻¹ * ‖u‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (sq_nonneg _))
      have h := graph1_norm_sq u
      nlinarith [sq_nonneg ‖read0 u‖]
    _ = ((R : ℝ)⁻¹ * ‖u‖) ^ 2 := by rw [mul_pow,inv_pow]
run_cmd recordBoundary "FOURIER_first_projection_finite_BEGIN"
set_option maxHeartbeats 300000 in
private theorem first_projection_finite (PC : HC →L[ℂ] HC)
    (hPC : FiniteDimensional ℂ PC.range) :
    FiniteDimensional ℝ ((realProjection PC).comp read0).range := by
  letI := realProjection_finite PC hPC
  apply Submodule.finiteDimensional_of_le (S₂ := (realProjection PC).range)
  rintro y ⟨u,rfl⟩
  exact ⟨read0 u,rfl⟩

private def slotsProjection (F : H12 →L[ℝ] H12) : W1 →L[ℝ] W1 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : FirstSlots => H12)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j => F.comp (proj1 j))
private theorem slotsProjection_apply (F : H12 →L[ℝ] H12) (u : W1) (j : FirstSlots) :
    (slotsProjection F u).ofLp j = F (u.ofLp j) := rfl
run_cmd recordBoundary "FOURIER_projected_mem_graph1_BEGIN"
set_option maxHeartbeats 300000 in
private theorem projected_mem_graph1 (R : ℕ) (PC : HC →L[ℂ] HC)
    (hPC : ∀ f k, scalarCoeff k (PC f) = if k ∈ modes R then scalarCoeff k f else 0)
    (hreal : ∀ (r : FibreIndex) (f : H12),
      scalarReal (PC ((coord r).compLpL 2 Haar4 f)) = PC ((coord r).compLpL 2 Haar4 f))
    (u : graph1) : slotsProjection (realProjection PC) u ∈ graph1 := by
  rw [graph1_mem]
  intro r j k
  rw [slotsProjection_apply,slotsProjection_apply,
    realProjection_coeff R PC hPC hreal,realProjection_coeff R PC hPC hreal]
  by_cases hk : k ∈ modes R
  · simp only [if_pos hk]
    exact ((graph1_mem _).mp u.property) r j k
  · simp [hk]
private def firstGraphProjection (R : ℕ) (PC : HC →L[ℂ] HC)
    (hPC : ∀ f k, scalarCoeff k (PC f) = if k ∈ modes R then scalarCoeff k f else 0)
    (hreal : ∀ (r : FibreIndex) (f : H12),
      scalarReal (PC ((coord r).compLpL 2 Haar4 f)) = PC ((coord r).compLpL 2 Haar4 f)) :
    graph1 →L[ℝ] graph1 :=
  ((slotsProjection (realProjection PC)).comp graph1.subtypeL).codRestrict graph1
    (projected_mem_graph1 R PC hPC hreal)

run_cmd recordBoundary "FOURIER_finite_range_comp_right_BEGIN"
set_option maxHeartbeats 300000 in
private theorem finite_range_comp_right {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (F : Y →L[ℝ] Z) (D : X →L[ℝ] Y) (hF : FiniteDimensional ℝ F.range) :
    FiniteDimensional ℝ (F.comp D).range := by
  letI := hF
  apply Submodule.finiteDimensional_of_le (S₂ := F.range)
  rintro y ⟨x,rfl⟩
  exact ⟨D x,rfl⟩
run_cmd recordBoundary "FOURIER_finite_range_injective_comp_BEGIN"
set_option maxHeartbeats 300000 in
private theorem finite_range_injective_comp {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (F : X →L[ℝ] Y) (L : Y →L[ℝ] Z) (hL : Function.Injective L)
    (hF : FiniteDimensional ℝ (L.comp F).range) : FiniteDimensional ℝ F.range := by
  classical
  letI := hF
  let m : F.range →ₗ[ℝ] (L.comp F).range :=
    { toFun := fun y => ⟨L y, by
        obtain ⟨x,hx⟩ := y.property
        exact ⟨x,by
          change L (F x) = L y
          change F x = (y : Y) at hx
          exact congrArg L hx⟩⟩
      map_add' := by intro y z; apply Subtype.ext; exact L.map_add _ _
      map_smul' := by intro a y; apply Subtype.ext; exact L.map_smul _ _ }
  exact FiniteDimensional.of_injective m (fun y z h =>
    Subtype.ext (hL (congrArg Subtype.val h)))
run_cmd recordBoundary "FOURIER_slotsProjection_finite_BEGIN"
set_option maxHeartbeats 300000 in
private theorem slotsProjection_finite (F : H12 →L[ℝ] H12)
    (hF : FiniteDimensional ℝ F.range) : FiniteDimensional ℝ (slotsProjection F).range := by
  classical
  letI := hF
  let A : W1 →L[ℝ] (FirstSlots → F.range) := ContinuousLinearMap.pi fun j =>
    F.rangeRestrict.comp (proj1 j)
  let B : (FirstSlots → F.range) →L[ℝ] W1 :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : FirstSlots => H12)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun j => F.range.subtypeL.comp (ContinuousLinearMap.proj j))
  have hfac : slotsProjection F = B.comp A := by
    apply ContinuousLinearMap.ext
    intro u
    apply WithLp.ofLp_injective 2
    funext j
    rfl
  rw [hfac]
  exact finite_range_comp_right B A inferInstance
run_cmd recordBoundary "FOURIER_firstGraphProjection_finite_BEGIN"
set_option maxHeartbeats 300000 in
private theorem firstGraphProjection_finite (R : ℕ) (PC : HC →L[ℂ] HC)
    (hPC : ∀ f k, scalarCoeff k (PC f) = if k ∈ modes R then scalarCoeff k f else 0)
    (hreal : ∀ (r : FibreIndex) (f : H12),
      scalarReal (PC ((coord r).compLpL 2 Haar4 f)) = PC ((coord r).compLpL 2 Haar4 f))
    (hfinite : FiniteDimensional ℂ PC.range) :
    FiniteDimensional ℝ (firstGraphProjection R PC hPC hreal).range := by
  apply finite_range_injective_comp _ graph1.subtypeL Subtype.coe_injective
  have he : graph1.subtypeL.comp (firstGraphProjection R PC hPC hreal) =
      (slotsProjection (realProjection PC)).comp graph1.subtypeL := rfl
  rw [he]
  exact finite_range_comp_right _ _ (slotsProjection_finite _ (realProjection_finite PC hfinite))
private def secondDirection (z : graph2) (s : FirstSlots) (j : Fin 4) : H12 :=
  s.elim ((z : W2).ofLp (some (j,none))) (fun i => (z : W2).ofLp (some (i,some j)))
private theorem secondDirection_coeff (z : graph2) (s : FirstSlots) (r : FibreIndex)
    (j : Fin 4) (k : Fin 4 → ℤ) :
    fcRead r k (secondDirection z s j) =
      frequency j k * fcRead r k ((lower21 z : W1).ofLp s) := by
  obtain ⟨hfirst,hsecond⟩ := (graph2_mem _).mp z.property
  cases s with
  | none => exact hfirst r j k
  | some i => exact hsecond r i j k
run_cmd recordBoundary "FOURIER_secondDirection_norm_BEGIN"
set_option maxHeartbeats 300000 in
private theorem secondDirection_norm (z : graph2) :
    (∑ s : FirstSlots, ∑ j : Fin 4, ‖secondDirection z s j‖ ^ 2) ≤ ‖z‖ ^ 2 := by
  change _ ≤ ‖(z : W2)‖ ^ 2
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_option,Fintype.sum_option]
  simp only [Fintype.sum_prod_type,Fintype.sum_option,secondDirection,Option.elim_none,Option.elim_some]
  rw [Finset.sum_add_distrib]
  nlinarith [sq_nonneg ‖(z : W2).ofLp none‖]

run_cmd recordBoundary "FOURIER_second_projection_tail_BEGIN"
set_option maxHeartbeats 300000 in
private theorem second_projection_tail (R : ℕ) (hR : 0 < R) (PC : HC →L[ℂ] HC)
    (hPC : ∀ f k, scalarCoeff k (PC f) = if k ∈ modes R then scalarCoeff k f else 0)
    (hreal : ∀ (r : FibreIndex) (f : H12),
      scalarReal (PC ((coord r).compLpL 2 Haar4 f)) = PC ((coord r).compLpL 2 Haar4 f))
    (htail : ∀ (f : HC) (g : Fin 4 → HC),
      (∀ j k, scalarCoeff k (g j) = frequency j k * scalarCoeff k f) →
      ‖f - PC f‖ ^ 2 ≤ ((R : ℝ) ^ 2)⁻¹ * ∑ j : Fin 4, ‖g j‖ ^ 2) :
    ‖lower21 - (firstGraphProjection R PC hPC hreal).comp lower21‖ ≤ (R : ℝ)⁻¹ := by
  have hR0 : 0 ≤ (R : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg R)
  apply ContinuousLinearMap.opNorm_le_bound _ hR0
  intro z
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hR0 (norm_nonneg _))).mp
  change ‖(lower21 z : W1) - slotsProjection (realProjection PC) (lower21 z)‖ ^ 2 ≤ _
  rw [PiLp.norm_sq_eq_of_L2]
  change (∑ s : FirstSlots,
    ‖(lower21 z : W1).ofLp s - realProjection PC ((lower21 z : W1).ofLp s)‖ ^ 2) ≤ _
  calc
    _ ≤ ∑ s : FirstSlots, ((R : ℝ) ^ 2)⁻¹ * ∑ j : Fin 4, ‖secondDirection z s j‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro s _
      exact realProjection_tail R PC hreal htail _ _ (secondDirection_coeff z s)
    _ = ((R : ℝ) ^ 2)⁻¹ * ∑ s : FirstSlots, ∑ j : Fin 4, ‖secondDirection z s j‖ ^ 2 :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ ((R : ℝ) ^ 2)⁻¹ * ‖z‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (secondDirection_norm z) (inv_nonneg.mpr (sq_nonneg _))
    _ = ((R : ℝ)⁻¹ * ‖z‖) ^ 2 := by rw [mul_pow,inv_pow]

private instance graph1Complete : CompleteSpace graph1 := graph1_closed.completeSpace_coe
private instance graph2Complete : CompleteSpace graph2 := graph2_closed.completeSpace_coe
private theorem finite_range_compact {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : X →L[ℝ] Y) (hF : FiniteDimensional ℝ F.range) : IsCompactOperator (F : X → Y) := by
  letI := hF
  have h := (isCompactOperator_of_locallyCompactSpace_dom F.rangeRestrict).clm_comp F.range.subtypeL
  exact h
private theorem compact_of_fourier_tails {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (J : X →L[ℝ] Y) (F : ℕ → X →L[ℝ] Y)
    (hfin : ∀ n, FiniteDimensional ℝ (F n).range)
    (hbound : ∀ n, ‖J - F n‖ ≤ ((n : ℝ) + 1)⁻¹) : IsCompactOperator (J : X → Y) := by
  have hlim : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hnorm : Tendsto (fun n => ‖F n - J‖) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => norm_nonneg _)
      (fun n => by simpa only [norm_sub_rev] using hbound n) hlim
  exact isCompactOperator_of_tendsto (tendsto_iff_norm_sub_tendsto_zero.mpr hnorm)
    (Eventually.of_forall fun n => finite_range_compact (F n) (hfin n))

run_cmd recordBoundary "FOURIER_lower21_injective_BEGIN"
set_option maxHeartbeats 300000 in
private theorem lower21_injective : Function.Injective lower21 := by
  intro u v huv
  have hzero : (u : W2).ofLp none = (v : W2).ofLp none :=
    congrArg (fun z : graph1 => read0 z) huv
  have hfirst (i : Fin 4) : (u : W2).ofLp (some (i,none)) = (v : W2).ofLp (some (i,none)) :=
    congrArg (fun z : graph1 => (z : W1).ofLp (some i)) huv
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  funext s
  cases s with
  | none => exact hzero
  | some p =>
    obtain ⟨i,j⟩ := p
    cases j with
    | none => exact hfirst i
    | some j =>
      apply sub_eq_zero.mp
      apply fcRead_separates
      intro r k
      rw [map_sub,((graph2_mem _).mp u.property).2 r i j k,
        ((graph2_mem _).mp v.property).2 r i j k,hfirst,sub_self]

run_cmd recordBoundary "FOURIER_GRAPH_PROJECTIONS_BEGIN"
private theorem actual_graph_fourier_projections (R : ℕ) (hR : 0 < R) :
    ∃ (F10 : graph1 →L[ℝ] H12) (F21 : graph2 →L[ℝ] graph1),
      FiniteDimensional ℝ F10.range ∧ FiniteDimensional ℝ F21.range ∧
      (∀ u r k, fcRead r k (F10 u) = if k ∈ modes R then fcRead r k (read0 u) else 0) ∧
      (∀ z j r k, fcRead r k ((F21 z : W1).ofLp j) =
        if k ∈ modes R then fcRead r k ((lower21 z : W1).ofLp j) else 0) ∧
      ‖read0 - F10‖ ≤ (R : ℝ)⁻¹ ∧ ‖lower21 - F21‖ ≤ (R : ℝ)⁻¹ := by
  obtain ⟨PC,hPC,hfin,htail,hreal⟩ := scalar_cube_projection_real R hR
  let F10 := (realProjection PC).comp read0
  let F21 := (firstGraphProjection R PC hPC hreal).comp lower21
  refine ⟨F10,F21,first_projection_finite PC hfin,?_,?_,?_,
    first_projection_tail R hR PC hreal htail,second_projection_tail R hR PC hPC hreal htail⟩
  · exact finite_range_comp_right _ lower21 (firstGraphProjection_finite R PC hPC hreal hfin)
  · intro u r k
    exact realProjection_coeff R PC hPC hreal (read0 u) r k
  · intro z j r k
    change fcRead r k ((slotsProjection (realProjection PC) (lower21 z)).ofLp j) = _
    rw [slotsProjection_apply,realProjection_coeff R PC hPC hreal]

run_cmd recordBoundary "FOURIER_GRAPH_COMPACTNESS_BEGIN"
private theorem actual_graph_compact_inclusions :
    IsCompactOperator (read0 : graph1 → H12) ∧ IsCompactOperator (lower21 : graph2 → graph1) := by
  classical
  have hex (n : ℕ) := actual_graph_fourier_projections (n+1) (by omega)
  choose F10 F21 hfinite10 hfinite21 hcoeff10 hcoeff21 htail10 htail21 using hex
  constructor
  · exact compact_of_fourier_tails read0 F10 hfinite10
      (by intro n; simpa only [Nat.cast_add,Nat.cast_one] using htail10 n)
  · exact compact_of_fourier_tails lower21 F21 hfinite21
      (by intro n; simpa only [Nat.cast_add,Nat.cast_one] using htail21 n)
end RealFourierProjection



section PeriodicOperators
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
private def physicalRead (z : Torus4) : E4 :=
  WithLp.toLp 2 (period • (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1 / 2 : ℝ)) z).1)
private theorem physicalRead_measurable : Measurable physicalRead :=
  FourTorusPhysicalChartScalingAndFourier.original_four_torus_physical_box_scaled_fourier_measure.1.measurable
private theorem physicalRead_in_closed (z : Torus4) : physicalRead z ∈ closedBox := by
  have h := (FourTorusPhysicalChartScalingAndFourier.original_four_torus_physical_box_scaled_fourier_measure.2.2.1 z).1
  intro j
  exact ⟨(h j).1.le,(h j).2⟩
private theorem closedBox_compact : IsCompact closedBox := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)
  have hc : IsCompact (Set.univ.pi (fun _ : Fin 4 => Icc (-Real.pi) Real.pi)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  have he : closedBox = e.symm '' Set.univ.pi (fun _ : Fin 4 => Icc (-Real.pi) Real.pi) := by
    ext x
    constructor
    · intro hx
      exact ⟨x.ofLp,by simpa only [closedBox,Set.mem_setOf_eq,Set.mem_univ_pi] using hx,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      intro j
      exact hy j (Set.mem_univ j)
  rw [he]
  exact hc.image e.symm.continuous
private theorem coefficient_bound (a : E4 → End12) (ha : Continuous a) :
    ∃ K ≥ 0, ∀ z : Torus4, ‖a (physicalRead z)‖ ≤ K := by
  obtain ⟨K,hK⟩ := closedBox_compact.bddAbove_image ha.norm.continuousOn
  exact ⟨max K 0,le_max_right _ _,fun z =>
    (hK ⟨physicalRead z,physicalRead_in_closed z,rfl⟩).trans (le_max_left _ _)⟩
private theorem variable_memLp (a : Torus4 → End12) (ha : AEStronglyMeasurable a Haar4)
    (K : ℝ) (hb : ∀ z, ‖a z‖ ≤ K) (u : H12) :
    MemLp (fun z => a z (u z)) 2 Haar4 := by
  apply ((Lp.memLp u).norm.const_mul K).mono'
  · exact (ContinuousLinearMap.id ℝ End12).aestronglyMeasurable_comp₂ ha (Lp.aestronglyMeasurable u)
  · exact ae_of_all _ fun z => ((a z).le_opNorm (u z)).trans
      (mul_le_mul_of_nonneg_right (hb z) (norm_nonneg _))
private def variableLp (a : Torus4 → End12) (ha : AEStronglyMeasurable a Haar4)
    (K : ℝ) (hb : ∀ z, ‖a z‖ ≤ K) (u : H12) : H12 :=
  (variable_memLp a ha K hb u).toLp (fun z => a z (u z))
private theorem variableLp_value (a : Torus4 → End12) (ha : AEStronglyMeasurable a Haar4)
    (K : ℝ) (hb : ∀ z, ‖a z‖ ≤ K) (u : H12) :
    variableLp a ha K hb u =ᵐ[Haar4] fun z => a z (u z) :=
  (variable_memLp a ha K hb u).coeFn_toLp
private def variableLinear (a : Torus4 → End12) (ha : AEStronglyMeasurable a Haar4)
    (K : ℝ) (hb : ∀ z, ‖a z‖ ≤ K) : H12 →ₗ[ℝ] H12 where
  toFun := variableLp a ha K hb
  map_add' := by
    intro u v
    apply Lp.ext
    filter_upwards [variableLp_value a ha K hb (u+v),variableLp_value a ha K hb u,
      variableLp_value a ha K hb v,Lp.coeFn_add u v,
      Lp.coeFn_add (variableLp a ha K hb u) (variableLp a ha K hb v)] with z huv hu hv hs ht
    change variableLp a ha K hb (u+v) z = (variableLp a ha K hb u + variableLp a ha K hb v) z
    rw [huv,ht,hs]
    change a z (u z + v z) = variableLp a ha K hb u z + variableLp a ha K hb v z
    rw [hu,hv,map_add]
  map_smul' := by
    intro c u
    apply Lp.ext
    filter_upwards [variableLp_value a ha K hb (c • u),variableLp_value a ha K hb u,
      Lp.coeFn_smul c u,Lp.coeFn_smul c (variableLp a ha K hb u)] with z hcu hu hs ht
    change variableLp a ha K hb (c • u) z = (c • variableLp a ha K hb u) z
    rw [hcu,ht,hs]
    change a z (c • u z) = c • variableLp a ha K hb u z
    rw [hu,map_smul]
private theorem variableLinear_bound (a : Torus4 → End12) (ha : AEStronglyMeasurable a Haar4)
    (K : ℝ) (hb : ∀ z, ‖a z‖ ≤ K) (u : H12) : ‖variableLinear a ha K hb u‖ ≤ K * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [variableLp_value a ha K hb u] with z hz
  change ‖variableLp a ha K hb u z‖ ≤ _
  rw [hz]
  exact ((a z).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hb z) (norm_nonneg _))
private def variableMultiplier (a : Torus4 → End12) (ha : AEStronglyMeasurable a Haar4)
    (K : ℝ) (hb : ∀ z, ‖a z‖ ≤ K) : H12 →L[ℝ] H12 :=
  (variableLinear a ha K hb).mkContinuous K (variableLinear_bound a ha K hb)
private def coefficientMultiplier (a : E4 → End12) (ha : Continuous a) : H12 →L[ℝ] H12 :=
  variableMultiplier (a ∘ physicalRead) (ha.aestronglyMeasurable.comp_measurable physicalRead_measurable)
    (coefficient_bound a ha).choose (coefficient_bound a ha).choose_spec.2
private theorem coefficientMultiplier_value (a : E4 → End12) (ha : Continuous a) (u : H12) :
    coefficientMultiplier a ha u =ᵐ[Haar4] fun z => a (physicalRead z) (u z) :=
  variableLp_value (a ∘ physicalRead) (ha.aestronglyMeasurable.comp_measurable physicalRead_measurable)
    (coefficient_bound a ha).choose (coefficient_bound a ha).choose_spec.2 u

run_cmd recordBoundary "ACTUAL_PERIODIC_FIRST_ORDER_MAPS_BEGIN"
private def graphDerivative (j : Fin 4) : graph1 →L[ℝ] H12 := (proj1 (some j)).comp graph1.subtypeL
private def periodicDifferential (A : Fin 4 → E4 → End12) (hA : ∀ j, Continuous (A j))
    (B : E4 → End12) (hB : Continuous B) : graph1 →L[ℝ] H12 :=
  (∑ j : Fin 4, (coefficientMultiplier (A j) (hA j)).comp (graphDerivative j)) +
    (coefficientMultiplier B hB).comp read0
private theorem periodicDifferential_value (A : Fin 4 → E4 → End12) (hA : ∀ j, Continuous (A j))
    (B : E4 → End12) (hB : Continuous B) (u : graph1) :
    periodicDifferential A hA B hB u =ᵐ[Haar4] fun z =>
      (∑ j : Fin 4, A j (physicalRead z) ((u : W1).ofLp (some j) z)) + B (physicalRead z) (read0 u z) := by
  have hj (j : Fin 4) := coefficientMultiplier_value (A j) (hA j) (graphDerivative j u)
  have hall := ae_all_iff.mpr hj
  have hsum := Lp.coeFn_fun_finsetSum Finset.univ
    (fun j : Fin 4 => coefficientMultiplier (A j) (hA j) (graphDerivative j u))
  filter_upwards [hall,hsum,coefficientMultiplier_value B hB (read0 u),
    Lp.coeFn_add (∑ j : Fin 4, coefficientMultiplier (A j) (hA j) (graphDerivative j u))
      (coefficientMultiplier B hB (read0 u))] with z hj hs hb ha
  change ((∑ j : Fin 4, coefficientMultiplier (A j) (hA j) (graphDerivative j u)) +
    coefficientMultiplier B hB (read0 u)) z = _
  rw [ha]
  change (∑ j : Fin 4, coefficientMultiplier (A j) (hA j) (graphDerivative j u)) z +
    coefficientMultiplier B hB (read0 u) z = _
  rw [hs,hb]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => hj j)
private def adjointLower (A : Fin 4 → E4 → End12) (B : E4 → End12) (x : E4) : End12 :=
  (B x).adjoint - ∑ j : Fin 4, (fderiv ℝ (A j) x (EuclideanSpace.single j (1 : ℝ))).adjoint
private theorem adjointLower_continuous (A : Fin 4 → E4 → End12) (hA : ∀ j, ContDiff ℝ ∞ (A j))
    (B : E4 → End12) (hB : Continuous B) : Continuous (adjointLower A B) := by
  apply (ContinuousLinearMap.adjoint.continuous.comp hB).sub
  apply continuous_finset_sum
  intro j _
  exact ContinuousLinearMap.adjoint.continuous.comp
    (((hA j).continuous_fderiv (by simp)).clm_apply continuous_const)
private def periodicFormalAdjoint (A : Fin 4 → E4 → End12) (hA : ∀ j, ContDiff ℝ ∞ (A j))
    (B : E4 → End12) (hB : Continuous B) : graph1 →L[ℝ] H12 :=
  periodicDifferential (fun j x => -(A j x).adjoint)
    (fun j => (ContinuousLinearMap.adjoint.continuous.comp (hA j).continuous).neg)
    (adjointLower A B) (adjointLower_continuous A hA B hB)
private theorem periodicFormalAdjoint_value (A : Fin 4 → E4 → End12) (hA : ∀ j, ContDiff ℝ ∞ (A j))
    (B : E4 → End12) (hB : Continuous B) (u : graph1) :
    periodicFormalAdjoint A hA B hB u =ᵐ[Haar4] fun z =>
      -(∑ j : Fin 4, (A j (physicalRead z)).adjoint ((u : W1).ofLp (some j) z)) +
        ((B (physicalRead z)).adjoint - ∑ j : Fin 4,
          (fderiv ℝ (A j) (physicalRead z) (EuclideanSpace.single j (1 : ℝ))).adjoint) (read0 u z) := by
  have h := periodicDifferential_value (fun j x => -(A j x).adjoint)
    (fun j => (ContinuousLinearMap.adjoint.continuous.comp (hA j).continuous).neg)
    (adjointLower A B) (adjointLower_continuous A hA B hB) u
  filter_upwards [h] with z hz
  change periodicFormalAdjoint A hA B hB u z = _
  exact hz.trans (by simp only [neg_apply,Finset.sum_neg_distrib,adjointLower])
end PeriodicOperators



section PeriodicCalculus
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : (volume : Measure UnitAddCircle).IsAddRightInvariant :=
  inferInstanceAs AddCircle.haarAddCircle.IsAddRightInvariant
private def physicalTorus (x : E4) : Torus4 := fun j => ((x.ofLp j / period : ℝ) : UnitAddCircle)
private theorem physicalTorus_read (z : Torus4) : physicalTorus (physicalRead z) = z :=
  (FourTorusPhysicalChartScalingAndFourier.original_four_torus_physical_box_scaled_fourier_measure.2.2.1 z).2
private theorem physicalTorus_add (x y : E4) : physicalTorus (x+y) = physicalTorus x + physicalTorus y := by
  ext j
  change (((x.ofLp j + y.ofLp j) / period : ℝ) : UnitAddCircle) = _
  rw [add_div]
  rfl
private theorem same_physical_torus_lattice (x y : E4) (h : physicalTorus y = physicalTorus x) :
    ∃ n : Fin 4 → ℤ, y = x + lattice n := by
  classical
  have hex (j : Fin 4) : ∃ n : ℤ, (n : ℝ) = (y.ofLp j - x.ofLp j) / period := by
    have hj := congrArg (fun z : Torus4 => z j) h
    have hz : (((y.ofLp j / period - x.ofLp j / period : ℝ)) : UnitAddCircle) = 0 :=
      sub_eq_zero.mpr hj
    obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp hz
    refine ⟨n,?_⟩
    simpa only [zsmul_eq_mul,mul_one,sub_div] using hn
  choose n hn using hex
  refine ⟨n,?_⟩
  apply WithLp.ofLp_injective 2
  funext j
  change y.ofLp j = x.ofLp j + period * (n j : ℝ)
  have hnj := (eq_div_iff period_pos.ne').mp (hn j)
  nlinarith only [hnj]
private theorem periodic_read_value {F : Type*} (f : E4 → F)
    (hp : ∀ n x, f (x+lattice n) = f x) (x : E4) :
    f (physicalRead (physicalTorus x)) = f x := by
  obtain ⟨n,hn⟩ := same_physical_torus_lattice x (physicalRead (physicalTorus x)) (physicalTorus_read _)
  rw [hn,hp]
private theorem periodic_translated_read_value {F : Type*} (f : E4 → F)
    (hp : ∀ n x, f (x+lattice n) = f x) (z : Torus4) (x : E4) :
    f (physicalRead (z+physicalTorus x)) = f (physicalRead z+x) := by
  have h : z + physicalTorus x = physicalTorus (physicalRead z+x) := by
    rw [physicalTorus_add,physicalTorus_read]
  rw [h]
  exact periodic_read_value f hp _
private theorem physical_integrable (f : E4 → ℂ) (hf : Continuous f) :
    Integrable (f ∘ physicalRead) Haar4 := by
  obtain ⟨K,hK⟩ := closedBox_compact.bddAbove_image hf.norm.continuousOn
  exact (integrable_const K).mono' (hf.aestronglyMeasurable.comp_measurable physicalRead_measurable)
    (ae_of_all _ fun z => hK ⟨physicalRead z,physicalRead_in_closed z,rfl⟩)

run_cmd recordBoundary "PERIODIC_HAAR_DERIVATIVE_BEGIN"
set_option maxHeartbeats 500000 in
private theorem periodic_integral_derivative_zero (f : E4 → ℂ) (hf : ContDiff ℝ ∞ f)
    (hp : ∀ n x, f (x+lattice n) = f x) (j : Fin 4) :
    (∫ z : Torus4, fderiv ℝ f (physicalRead z) (EuclideanSpace.single j (1 : ℝ)) ∂Haar4) = 0 := by
  let d : E4 := EuclideanSpace.single j 1
  let F (t : ℝ) (z : Torus4) : ℂ := f (physicalRead z + t • d)
  let F' (t : ℝ) (z : Torus4) : ℂ := fderiv ℝ f (physicalRead z + t • d) d
  have hdf : Continuous (fun x : E4 => fderiv ℝ f x d) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcompact := closedBox_compact.prod (isCompact_Icc : IsCompact (Icc (-1 : ℝ) 1))
  have hcont : Continuous (fun p : E4 × ℝ => ‖fderiv ℝ f (p.1+p.2 • d) d‖) :=
    (hdf.comp (continuous_fst.add (continuous_snd.smul continuous_const))).norm
  obtain ⟨K,hK⟩ := hcompact.bddAbove_image hcont.continuousOn
  have hF (t : ℝ) : AEStronglyMeasurable (F t) Haar4 :=
    ((hf.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable.comp_measurable
      physicalRead_measurable)
  have hF' (t : ℝ) : AEStronglyMeasurable (F' t) Haar4 :=
    ((hdf.comp (continuous_id.add continuous_const)).aestronglyMeasurable.comp_measurable
      physicalRead_measurable)
  have hbound : ∀ᵐ z ∂Haar4, ∀ t ∈ Ioo (-1 : ℝ) 1, ‖F' t z‖ ≤ K := by
    apply ae_of_all
    intro z t ht
    exact hK ⟨(physicalRead z,t),⟨physicalRead_in_closed z,⟨ht.1.le,ht.2.le⟩⟩,rfl⟩
  have hdiff : ∀ᵐ z ∂Haar4, ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun t => F t z) (F' t z) t := by
    apply ae_of_all
    intro z t _
    have hline : HasDerivAt (fun t : ℝ => physicalRead z+t • d) d t := by
      simpa only [id_eq,one_smul] using (hasDerivAt_id t).smul_const d |>.const_add (physicalRead z)
    exact ((hf.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t hline
  have hFzero : Integrable (F 0) Haar4 := by
    simpa only [F,_root_.zero_smul,add_zero,Function.comp_def] using physical_integrable f hf.continuous
  have hder := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))
    (Eventually.of_forall hF) hFzero (hF' 0) hbound (integrable_const K) hdiff).2
  have hint (t : ℝ) : (∫ z : Torus4, F t z ∂Haar4) = ∫ z : Torus4, F 0 z ∂Haar4 := by
    have h := integral_add_right_eq_self (μ := Haar4) (fun z => f (physicalRead z)) (physicalTorus (t • d))
    simpa only [periodic_translated_read_value f hp,F,_root_.zero_smul,add_zero] using h
  have hz : HasDerivAt (fun t => ∫ z : Torus4, F t z ∂Haar4) 0 0 := by
    convert hasDerivAt_const (0 : ℝ) (∫ z : Torus4, F 0 z ∂Haar4) using 1
    funext t
    exact hint t
  have heq := hder.unique hz
  simpa only [F',_root_.zero_smul,add_zero] using heq

private def realFrequency (k : Fin 4 → ℤ) : E4 →L[ℝ] ℝ :=
  ∑ j : Fin 4, (k j : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) j
private theorem realFrequency_apply (k : Fin 4 → ℤ) (x : E4) :
    realFrequency k x = ∑ j : Fin 4, (k j : ℝ) * x.ofLp j := by
  simp only [realFrequency,_root_.sum_apply,smul_apply]
  rfl
private theorem realFrequency_basis (k : Fin 4 → ℤ) (j : Fin 4) :
    realFrequency k (EuclideanSpace.single j (1 : ℝ)) = k j := by
  rw [realFrequency_apply]
  simp [EuclideanSpace.single_apply,mul_ite]
private def wavePhase (k : Fin 4 → ℤ) : E4 →L[ℝ] ℂ :=
  -Complex.I • Complex.ofRealCLM.comp (realFrequency k)
private def physicalWave (k : Fin 4 → ℤ) (x : E4) : ℂ := Complex.exp (wavePhase k x)
private theorem physicalWave_exact (k : Fin 4 → ℤ) (x : E4) :
    physicalWave k x = Complex.exp (-Complex.I * ∑ j : Fin 4, (k j : ℂ) * (x.ofLp j : ℂ)) := by
  unfold physicalWave wavePhase
  change Complex.exp (-Complex.I * (realFrequency k x : ℂ)) = _
  rw [realFrequency_apply]
  push_cast
  rfl
private theorem physicalWave_smooth (k : Fin 4 → ℤ) : ContDiff ℝ ∞ (physicalWave k) :=
  Complex.contDiff_exp.comp (wavePhase k).contDiff
private theorem physicalWave_derivative (k : Fin 4 → ℤ) (j : Fin 4) (x : E4) :
    fderiv ℝ (physicalWave k) x (EuclideanSpace.single j (1 : ℝ)) =
      -frequency j k * physicalWave k x := by
  have h := (Complex.hasStrictFDerivAt_exp_real (wavePhase k x)).hasFDerivAt.comp x
    (wavePhase k).hasFDerivAt
  change (fderiv ℝ (Complex.exp ∘ (wavePhase k : E4 → ℂ)) x) (EuclideanSpace.single j 1) = _
  rw [h.fderiv]
  change Complex.exp (wavePhase k x) * (-Complex.I * (realFrequency k (EuclideanSpace.single j 1) : ℂ)) = _
  rw [realFrequency_basis]
  push_cast
  dsimp only [physicalWave,frequency]
  ring
private theorem realFrequency_lattice (k n : Fin 4 → ℤ) :
    realFrequency k (lattice n) = period * ((∑ j : Fin 4, k j * n j : ℤ) : ℝ) := by
  rw [realFrequency_apply]
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change (k j : ℝ) * (period * (n j : ℝ)) = _
  ring
private theorem physicalWave_periodic (k : Fin 4 → ℤ) (n : Fin 4 → ℤ) (x : E4) :
    physicalWave k (x+lattice n) = physicalWave k x := by
  have hl : wavePhase k (lattice n) = ((-(∑ j : Fin 4, k j * n j) : ℤ) : ℂ) *
      (2 * (Real.pi : ℂ) * Complex.I) := by
    change -Complex.I * (realFrequency k (lattice n) : ℂ) = _
    rw [realFrequency_lattice]
    dsimp only [period]
    push_cast
    ring
  unfold physicalWave
  rw [map_add,Complex.exp_add,hl,Complex.exp_int_mul_two_pi_mul_I,mul_one]
private theorem physical_fourier_integral (f : E4 → ℂ) (k : Fin 4 → ℤ) :
    UnitAddTorus.mFourierCoeff (f ∘ physicalRead) k =
      ∫ z : Torus4, physicalWave k (physicalRead z) * f (physicalRead z) ∂Haar4 := by
  have hBase := FourTorusPhysicalChartScalingAndFourier.original_four_torus_physical_box_scaled_fourier_measure
  have hemb : MeasurableEmbedding physicalRead := hBase.1
  have hpres : MeasurePreserving physicalRead Haar4
      (ENNReal.ofReal ((period ^ 4)⁻¹) • (volume : Measure E4).restrict
        {x : E4 | ∀ j, x.ofLp j ∈ Ioc (-Real.pi) Real.pi}) := hBase.2.1
  have htransport (φ : E4 → ℂ) :
      (∫ z : Torus4, φ (physicalRead z) ∂Haar4) = (period ^ 4)⁻¹ •
        ∫ x : E4 in {x : E4 | ∀ j, x.ofLp j ∈ Ioc (-Real.pi) Real.pi}, φ x := by
    calc
      _ = ∫ x : E4, φ x ∂Measure.map physicalRead Haar4 := (hemb.integral_map φ).symm
      _ = _ := by rw [hpres.map_eq,integral_smul_measure,
        ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg period_pos.le _))]
  have ht := htransport (fun x => physicalWave k x * f x)
  have hc := hBase.2.2.2.2.2 f k
  change UnitAddTorus.mFourierCoeff (f ∘ physicalRead) k = _ at hc
  rw [hc]
  simpa only [physicalWave_exact,period] using ht.symm

run_cmd recordBoundary "SMOOTH_PERIODIC_FOURIER_DERIVATIVE_BEGIN"
private theorem smooth_periodic_fourier_derivative (f : E4 → ℂ) (hf : ContDiff ℝ ∞ f)
    (hp : ∀ n x, f (x+lattice n) = f x) (j : Fin 4) (k : Fin 4 → ℤ) :
    UnitAddTorus.mFourierCoeff ((fun x => fderiv ℝ f x (EuclideanSpace.single j (1 : ℝ))) ∘ physicalRead) k =
      frequency j k * UnitAddTorus.mFourierCoeff (f ∘ physicalRead) k := by
  let d : E4 := EuclideanSpace.single j 1
  let ψ : E4 → ℂ := fun x => physicalWave k x * f x
  have hψ : ContDiff ℝ ∞ ψ := (physicalWave_smooth k).mul hf
  have hpψ : ∀ n x, ψ (x+lattice n) = ψ x := by
    intro n x
    dsimp only [ψ]
    rw [physicalWave_periodic,hp]
  have hzero := periodic_integral_derivative_zero ψ hψ hpψ j
  have hdiff (x : E4) : fderiv ℝ ψ x d =
      -(frequency j k * (physicalWave k x * f x)) + physicalWave k x * fderiv ℝ f x d := by
    have h := ((physicalWave_smooth k).differentiable (by simp) x).hasFDerivAt.mul
      (hf.differentiable (by simp) x).hasFDerivAt
    change (fderiv ℝ (physicalWave k * f) x) d = _
    rw [h.fderiv]
    change physicalWave k x * fderiv ℝ f x d + f x * fderiv ℝ (physicalWave k) x d = _
    dsimp only [d]
    rw [physicalWave_derivative]
    ring
  have hint1 : Integrable (fun z : Torus4 => -(frequency j k * (physicalWave k (physicalRead z) * f (physicalRead z)))) Haar4 :=
    (physical_integrable _ ((physicalWave_smooth k).continuous.mul hf.continuous)).const_mul _ |>.neg
  have hint2 : Integrable (fun z : Torus4 => physicalWave k (physicalRead z) * fderiv ℝ f (physicalRead z) d) Haar4 :=
    physical_integrable _ ((physicalWave_smooth k).continuous.mul
      ((hf.continuous_fderiv (by simp)).clm_apply continuous_const))
  change (∫ z : Torus4, fderiv ℝ ψ (physicalRead z) d ∂Haar4) = 0 at hzero
  simp_rw [hdiff] at hzero
  rw [integral_add hint1 hint2,integral_neg,integral_const_mul] at hzero
  rw [physical_fourier_integral,physical_fourier_integral]
  change (∫ z : Torus4, physicalWave k (physicalRead z) * fderiv ℝ f (physicalRead z) d ∂Haar4) = _
  linear_combination hzero

private theorem physical_vector_memLp (f : E4 → C12) (hf : Continuous f) :
    MemLp (f ∘ physicalRead) 2 Haar4 := by
  obtain ⟨K,hK⟩ := closedBox_compact.bddAbove_image hf.norm.continuousOn
  apply (memLp_const K : MemLp (fun _ : Torus4 => K) 2 Haar4).mono'
    (hf.aestronglyMeasurable.comp_measurable physicalRead_measurable)
  exact ae_of_all _ fun z => hK ⟨physicalRead z,physicalRead_in_closed z,rfl⟩
private def physicalLp (f : E4 → C12) (hf : Continuous f) : H12 :=
  (physical_vector_memLp f hf).toLp (f ∘ physicalRead)
private theorem physicalLp_value (f : E4 → C12) (hf : Continuous f) :
    physicalLp f hf =ᵐ[Haar4] f ∘ physicalRead :=
  (physical_vector_memLp f hf).coeFn_toLp
private theorem physicalLp_coeff (f : E4 → C12) (hf : Continuous f) (r : FibreIndex) (k : Fin 4 → ℤ) :
    fcRead r k (physicalLp f hf) = UnitAddTorus.mFourierCoeff ((coord r ∘ f) ∘ physicalRead) k := by
  rw [fcRead_apply]
  unfold UnitAddTorus.mFourierCoeff
  apply integral_congr_ae
  filter_upwards [physicalLp_value f hf] with z hz
  rw [hz]
  rfl
private theorem physical_vector_jet1 (f : E4 → C12) (hf : ContDiff ℝ ∞ f)
    (hp : ∀ n x, f (x+lattice n) = f x) (r : FibreIndex) (j : Fin 4) (k : Fin 4 → ℤ) :
    fcRead r k (physicalLp (fun x => fderiv ℝ f x (EuclideanSpace.single j (1 : ℝ)))
      ((hf.continuous_fderiv (by simp)).clm_apply continuous_const)) =
      frequency j k * fcRead r k (physicalLp f hf.continuous) := by
  rw [physicalLp_coeff,physicalLp_coeff]
  have he (x : E4) : fderiv ℝ (coord r ∘ f) x (EuclideanSpace.single j (1 : ℝ)) =
      coord r (fderiv ℝ f x (EuclideanSpace.single j (1 : ℝ))) := by
    have h := (coord r).hasFDerivAt.comp x (hf.differentiable (by simp) x).hasFDerivAt
    rw [h.fderiv]
    rfl
  have h := smooth_periodic_fourier_derivative (coord r ∘ f)
    ((coord r).contDiff.comp hf) (by intro n x; simp only [Function.comp_apply,hp]) j k
  have he' (x : E4) : fderiv ℝ (fun y => coord r (f y)) x (EuclideanSpace.single j (1 : ℝ)) =
      coord r (fderiv ℝ f x (EuclideanSpace.single j (1 : ℝ))) := he x
  simpa only [Function.comp_def,he'] using h
private def smoothGraph1 (f : E4 → C12) (hf : ContDiff ℝ ∞ f)
    (hp : ∀ n x, f (x+lattice n) = f x) : graph1 :=
  ⟨WithLp.toLp 2 (fun s : FirstSlots => s.elim (physicalLp f hf.continuous)
    (fun j => physicalLp (fun x => fderiv ℝ f x (EuclideanSpace.single j (1 : ℝ)))
      ((hf.continuous_fderiv (by simp)).clm_apply continuous_const))),
    (graph1_mem _).mpr (physical_vector_jet1 f hf hp)⟩
private theorem smoothGraph1_values (f : E4 → C12) (hf : ContDiff ℝ ∞ f)
    (hp : ∀ n x, f (x+lattice n) = f x) :
    read0 (smoothGraph1 f hf hp) =ᵐ[Haar4] f ∘ physicalRead ∧
      ∀ j, graphDerivative j (smoothGraph1 f hf hp) =ᵐ[Haar4]
        fun z => fderiv ℝ f (physicalRead z) (EuclideanSpace.single j (1 : ℝ)) := by
  constructor
  · exact physicalLp_value f hf.continuous
  · intro j
    exact physicalLp_value (fun x => fderiv ℝ f x (EuclideanSpace.single j (1 : ℝ)))
      ((hf.continuous_fderiv (by simp)).clm_apply continuous_const)

private theorem physical_scalar_memLp (f : E4 → ℂ) (hf : Continuous f) : MemLp (f ∘ physicalRead) 2 Haar4 := by
  obtain ⟨K,hK⟩ := closedBox_compact.bddAbove_image hf.norm.continuousOn
  exact (memLp_const K : MemLp (fun _ : Torus4 => K) 2 Haar4).mono'
    (hf.aestronglyMeasurable.comp_measurable physicalRead_measurable)
    (ae_of_all _ fun z => hK ⟨physicalRead z,physicalRead_in_closed z,rfl⟩)
private def physicalScalarLp (f : E4 → ℂ) (hf : Continuous f) : HC :=
  (physical_scalar_memLp f hf).toLp (f ∘ physicalRead)
private theorem physicalScalarLp_value (f : E4 → ℂ) (hf : Continuous f) :
    physicalScalarLp f hf =ᵐ[Haar4] f ∘ physicalRead := (physical_scalar_memLp f hf).coeFn_toLp
private theorem physicalScalarLp_coeff (f : E4 → ℂ) (hf : Continuous f) (k : Fin 4 → ℤ) :
    scalarCoeff k (physicalScalarLp f hf) = UnitAddTorus.mFourierCoeff (f ∘ physicalRead) k := by
  rw [scalarCoeff_apply]
  unfold UnitAddTorus.mFourierCoeff
  apply integral_congr_ae
  filter_upwards [physicalScalarLp_value f hf] with z hz
  rw [hz]
private theorem scalar_periodic_test_jet (f : E4 → ℂ) (hf : ContDiff ℝ ∞ f)
    (hp : ∀ n x, f (x+lattice n) = f x) (j : Fin 4) (k : Fin 4 → ℤ) :
    scalarCoeff k (physicalScalarLp (fun x => fderiv ℝ f x (EuclideanSpace.single j 1))
      ((hf.continuous_fderiv (by simp)).clm_apply continuous_const)) =
      frequency j k * scalarCoeff k (physicalScalarLp f hf.continuous) := by
  rw [physicalScalarLp_coeff,physicalScalarLp_coeff]
  exact smooth_periodic_fourier_derivative f hf hp j k

private theorem fourier_physical_wave (f : Torus4 → ℂ) (k : Fin 4 → ℤ) :
    UnitAddTorus.mFourierCoeff f k = ∫ z : Torus4, physicalWave k (physicalRead z) * f z ∂Haar4 := by
  have h := physical_fourier_integral (fun x => f (physicalTorus x)) k
  simpa only [Function.comp_def,physicalTorus_read] using h
end PeriodicCalculus



section FlatSymbol
private def flatSymbol (ξ : Fin 4 → ℝ) : Gram4 :=
  !![-ξ 0,-ξ 1,-ξ 2,-ξ 3;
     -ξ 1, ξ 0,-ξ 3, ξ 2;
     -ξ 2, ξ 3, ξ 0,-ξ 1;
     -ξ 3,-ξ 2, ξ 1, ξ 0]
private theorem raw_at_identity (r j i : Fin 4) :
    rawCoefficient 1 r j i = flatSymbol (Pi.single j (1 : ℝ) : Fin 4 → ℝ) r i := by
  exact (FourCoordinatePhysicalCoulombNormalization.original_metric_coulomb_principal_and_normalized_weak_rows
    3 (fun _ _ _ => 0)).1 r j i
private def flatBlock (ξ : Fin 4 → ℝ) (v : C12) : C12 := WithLp.toLp 2 fun r =>
  Fin.cases (-1 : ℝ) (fun _ : Fin 3 => 1) r.2 * ∑ i : Fin 4, flatSymbol ξ r.2 i * v.ofLp (r.1,i)
private theorem flatBlock_norm (ξ : Fin 4 → ℝ) (v : C12) :
    ‖flatBlock ξ v‖ ^ 2 = (∑ j : Fin 4, (ξ j) ^ 2) * ‖v‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  simp only [flatBlock,WithLp.ofLp_toLp,Real.norm_eq_abs,sq_abs]
  norm_num [flatSymbol,Fin.sum_univ_succ,Matrix.of_apply]
  ring
private theorem principal_identity_component (j : Fin 4) (v : C12) (c : Fin 3) (r : Fin 4) :
    (principalCoefficient 1 j v).ofLp (c,r) =
      Fin.cases (-1 : ℝ) (fun _ : Fin 3 => 1) r *
        ∑ i : Fin 4, flatSymbol (Pi.single j (1 : ℝ) : Fin 4 → ℝ) r i * v.ofLp (c,i) := by
  change (∑ s : FibreIndex,
    (if c = s.1 then Fin.cases (-1 : ℝ) (fun _ : Fin 3 => 1) r * rawCoefficient 1 r j s.2 else 0) * v.ofLp s) = _
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  simp_rw [raw_at_identity]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring
private theorem flatSymbol_linear (ξ : Fin 4 → ℝ) (r i : Fin 4) :
    (∑ j : Fin 4, ξ j * flatSymbol (Pi.single j (1 : ℝ) : Fin 4 → ℝ) r i) = flatSymbol ξ r i := by
  fin_cases r <;> fin_cases i <;> norm_num [flatSymbol,Fin.sum_univ_succ,Pi.single_apply,Matrix.of_apply]
private theorem flat_symbol_value (ξ : Fin 4 → ℝ) (v : C12) :
    (∑ j : Fin 4, ξ j • principalCoefficient 1 j v) = flatBlock ξ v := by
  apply WithLp.ofLp_injective 2
  funext r
  obtain ⟨c,i⟩ := r
  have hread : (∑ j : Fin 4, ξ j • principalCoefficient 1 j v).ofLp (c,i) =
      ∑ j : Fin 4, ξ j * (principalCoefficient 1 j v).ofLp (c,i) := by
    change (EuclideanSpace.proj (𝕜 := ℝ) (c,i)) (∑ j : Fin 4, ξ j • principalCoefficient 1 j v) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact map_smul (EuclideanSpace.proj (𝕜 := ℝ) (c,i)) (ξ j) _
  rw [hread]
  simp_rw [principal_identity_component]
  change (∑ j : Fin 4, ξ j * (Fin.cases (-1 : ℝ) (fun _ : Fin 3 => 1) i *
    ∑ l : Fin 4, flatSymbol (Pi.single j (1 : ℝ) : Fin 4 → ℝ) i l * v.ofLp (c,l))) =
    Fin.cases (-1 : ℝ) (fun _ : Fin 3 => 1) i * ∑ l : Fin 4, flatSymbol ξ i l * v.ofLp (c,l)
  calc
    _ = Fin.cases (-1 : ℝ) (fun _ : Fin 3 => 1) i *
        ∑ l : Fin 4, (∑ j : Fin 4, ξ j * flatSymbol (Pi.single j (1 : ℝ) : Fin 4 → ℝ) i l) * v.ofLp (c,l) := by
      simp only [Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by simp_rw [flatSymbol_linear]
private theorem flat_symbol_isometry (ξ : Fin 4 → ℝ) (v : C12) :
    ‖∑ j : Fin 4, ξ j • principalCoefficient 1 j v‖ ^ 2 =
      (∑ j : Fin 4, (ξ j) ^ 2) * ‖v‖ ^ 2 := by
  rw [flat_symbol_value,flatBlock_norm]
end FlatSymbol



section FourierPairing
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
private theorem scalar_fourier_integration_by_parts (f g df dg : HC) (j : Fin 4)
    (hf : ∀ k, scalarCoeff k df = frequency j k * scalarCoeff k f)
    (hg : ∀ k, scalarCoeff k dg = frequency j k * scalarCoeff k g) :
    inner ℂ df g = -inner ℂ f dg := by
  have hparseval (u v : HC) : inner ℂ u v =
      ∑' k : Fin 4 → ℤ, inner ℂ (scalarCoeff k u) (scalarCoeff k v) := by
    rw [← UnitAddTorus.mFourierBasis.repr.inner_map_map u v,lp.inner_eq_tsum]
    congr 1
    funext k
    simp only [UnitAddTorus.mFourierBasis_repr,scalarCoeff_apply]
  rw [hparseval,hparseval,← tsum_neg]
  apply tsum_congr
  intro k
  rw [hf,hg]
  simp [RCLike.inner_apply,frequency,Complex.star_def]
  ring
private theorem real_inner_coordinates (f g : H12) :
    inner ℝ f g = ∑ r : FibreIndex, inner ℝ
      ((coord r).compLpL 2 Haar4 f) ((coord r).compLpL 2 Haar4 g) := by
  have h := norm_sq_coordinates (f+g)
  have hfg := norm_sq_coordinates f
  have hgg := norm_sq_coordinates g
  simp_rw [map_add,norm_add_sq_real] at h
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at h
  nlinarith [h,hfg,hgg]
private theorem scalar_real_inner_eq (f g : HC) : inner ℝ f g = (inner ℂ f g).re := by
  exact (real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two f g).trans
    (re_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two (𝕜 := ℂ) f g).symm
run_cmd recordBoundary "FOURIER_GRAPH_INTEGRATION_BY_PARTS_BEGIN"
private theorem graphDerivative_integration_by_parts (u v : graph1) (j : Fin 4) :
    inner ℝ (graphDerivative j u) (read0 v) = -inner ℝ (read0 u) (graphDerivative j v) := by
  rw [real_inner_coordinates,real_inner_coordinates,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro r _
  rw [scalar_real_inner_eq,scalar_real_inner_eq]
  have h := scalar_fourier_integration_by_parts
    ((coord r).compLpL 2 Haar4 (read0 u)) ((coord r).compLpL 2 Haar4 (read0 v))
    ((coord r).compLpL 2 Haar4 (graphDerivative j u)) ((coord r).compLpL 2 Haar4 (graphDerivative j v)) j
    (fun k => ((graph1_mem _).mp u.property) r j k)
    (fun k => ((graph1_mem _).mp v.property) r j k)
  rw [h,Complex.neg_re]

run_cmd recordBoundary "ARBITRARY_PERIODIC_SCALAR_TEST_IBP_BEGIN"
private theorem scalar_periodic_distribution_test (u du : HC) (j : Fin 4)
    (hu : ∀ k, scalarCoeff k du = frequency j k * scalarCoeff k u)
    (φ : E4 → ℂ) (hφ : ContDiff ℝ ∞ φ) (hpφ : ∀ n x, φ (x+lattice n) = φ x) :
    (∫ z : Torus4, φ (physicalRead z) * du z ∂Haar4) =
      -(∫ z : Torus4, fderiv ℝ φ (physicalRead z) (EuclideanSpace.single j 1) * u z ∂Haar4) := by
  let ψ : E4 → ℂ := fun x => (starRingEnd ℂ) (φ x)
  have hψ : ContDiff ℝ ∞ ψ := Complex.conjCLE.contDiff.comp hφ
  have hpψ : ∀ n x, ψ (x+lattice n) = ψ x := by intro n x; dsimp only [ψ]; rw [hpφ]
  let v := physicalScalarLp ψ hψ.continuous
  let dv := physicalScalarLp (fun x => fderiv ℝ ψ x (EuclideanSpace.single j 1))
    ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hjet := scalar_periodic_test_jet ψ hψ hpψ j
  have h := scalar_fourier_integration_by_parts v u dv du j hjet hu
  have hconjder (x : E4) : fderiv ℝ ψ x (EuclideanSpace.single j 1) =
      (starRingEnd ℂ) (fderiv ℝ φ x (EuclideanSpace.single j 1)) := by
    have hd := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x
      (hφ.differentiable (by simp) x).hasFDerivAt
    change (fderiv ℝ (Complex.conjCLE.toContinuousLinearMap ∘ φ) x) (EuclideanSpace.single j 1) = _
    rw [hd.fderiv]
    rfl
  have hv : inner ℂ v du = ∫ z : Torus4, φ (physicalRead z) * du z ∂Haar4 := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [physicalScalarLp_value ψ hψ.continuous] with z hz
    change inner ℂ (physicalScalarLp ψ hψ.continuous z) (du z) = _
    rw [hz]
    change inner ℂ ((starRingEnd ℂ) (φ (physicalRead z))) (du z) = _
    simp [RCLike.inner_apply]
    ring
  have hdv : inner ℂ dv u = ∫ z : Torus4,
      fderiv ℝ φ (physicalRead z) (EuclideanSpace.single j 1) * u z ∂Haar4 := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [physicalScalarLp_value (fun x => fderiv ℝ ψ x (EuclideanSpace.single j 1))
      ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const)] with z hz
    change inner ℂ (physicalScalarLp _ _ z) (u z) = _
    rw [hz]
    change inner ℂ (fderiv ℝ ψ (physicalRead z) (EuclideanSpace.single j 1)) (u z) = _
    rw [hconjder]
    simp [RCLike.inner_apply]
    ring
  rw [hv,hdv] at h
  linear_combination h
end FourierPairing



section PeriodicProducts
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
private theorem periodic_test_integrable (φ : E4 → ℂ) (hφ : Continuous φ) (u : HC) :
    Integrable (fun z : Torus4 => φ (physicalRead z) * u z) Haar4 := by
  let ψ : E4 → ℂ := fun x => (starRingEnd ℂ) (φ x)
  have hψ : Continuous ψ := Complex.conjCLE.continuous.comp hφ
  have h := L2.integrable_inner (𝕜 := ℂ) (physicalScalarLp ψ hψ) u
  apply h.congr
  filter_upwards [physicalScalarLp_value ψ hψ] with z hz
  rw [hz]
  change inner ℂ ((starRingEnd ℂ) (φ (physicalRead z))) (u z) = _
  simp [RCLike.inner_apply]
  ring
run_cmd recordBoundary "SCALAR_VARIABLE_COEFFICIENT_LEIBNIZ_BEGIN"
private theorem scalar_coefficient_leibniz (c : E4 → ℂ) (hc : ContDiff ℝ ∞ c)
    (hp : ∀ n x, c (x+lattice n) = c x) (u du : HC) (j : Fin 4)
    (hu : ∀ k, scalarCoeff k du = frequency j k * scalarCoeff k u) (k : Fin 4 → ℤ) :
    (∫ z : Torus4, physicalWave k (physicalRead z) * c (physicalRead z) * du z ∂Haar4) +
      (∫ z : Torus4, physicalWave k (physicalRead z) *
        fderiv ℝ c (physicalRead z) (EuclideanSpace.single j 1) * u z ∂Haar4) =
      frequency j k * ∫ z : Torus4, physicalWave k (physicalRead z) * c (physicalRead z) * u z ∂Haar4 := by
  let d : E4 := EuclideanSpace.single j 1
  let ψ : E4 → ℂ := fun x => physicalWave k x * c x
  have hψ : ContDiff ℝ ∞ ψ := (physicalWave_smooth k).mul hc
  have hpψ : ∀ n x, ψ (x+lattice n) = ψ x := by
    intro n x
    dsimp only [ψ]
    rw [physicalWave_periodic,hp]
  have h := scalar_periodic_distribution_test u du j hu ψ hψ hpψ
  have hd (x : E4) : fderiv ℝ ψ x d =
      -(frequency j k * (physicalWave k x * c x)) + physicalWave k x * fderiv ℝ c x d := by
    have hprod := ((physicalWave_smooth k).differentiable (by simp) x).hasFDerivAt.mul
      (hc.differentiable (by simp) x).hasFDerivAt
    change (fderiv ℝ (physicalWave k * c) x) d = _
    rw [hprod.fderiv]
    change physicalWave k x * fderiv ℝ c x d + c x * fderiv ℝ (physicalWave k) x d = _
    dsimp only [d]
    rw [physicalWave_derivative]
    ring
  have he : (fun z : Torus4 => fderiv ℝ ψ (physicalRead z) (EuclideanSpace.single j 1) * u z) =
      fun z => -(frequency j k * (physicalWave k (physicalRead z) * c (physicalRead z) * u z)) +
        physicalWave k (physicalRead z) * fderiv ℝ c (physicalRead z) d * u z := by
    funext z
    rw [show fderiv ℝ ψ (physicalRead z) (EuclideanSpace.single j 1) =
      -(frequency j k * (physicalWave k (physicalRead z) * c (physicalRead z))) +
        physicalWave k (physicalRead z) * fderiv ℝ c (physicalRead z) d from hd _]
    ring
  have hint := periodic_test_integrable (fun x => physicalWave k x * c x)
    ((physicalWave_smooth k).continuous.mul hc.continuous) u
  have hint' := periodic_test_integrable (fun x => physicalWave k x * fderiv ℝ c x d)
    ((physicalWave_smooth k).continuous.mul ((hc.continuous_fderiv (by simp)).clm_apply continuous_const)) u
  have hintneg : Integrable (fun z : Torus4 =>
      -(frequency j k * (physicalWave k (physicalRead z) * c (physicalRead z) * u z))) Haar4 :=
    (hint.const_mul _).neg
  have hsum := integral_add hintneg hint'
  rw [he,hsum,integral_neg,integral_const_mul] at h
  change (∫ z : Torus4, physicalWave k (physicalRead z) * c (physicalRead z) * du z ∂Haar4) = _ at h
  linear_combination h

private def matrixEntry (r s : FibreIndex) : End12 →L[ℝ] ℂ :=
  (coord r).comp (ContinuousLinearMap.apply ℝ C12 (EuclideanSpace.single s (1 : ℝ)))
private theorem matrixEntry_apply (r s : FibreIndex) (a : End12) :
    matrixEntry r s a = coord r (a (EuclideanSpace.single s (1 : ℝ))) := rfl
private theorem matrix_component_expansion (a : End12) (v : C12) (r : FibreIndex) :
    coord r (a v) = ∑ s : FibreIndex, matrixEntry r s a * (v.ofLp s : ℂ) := by
  have hv : (∑ s : FibreIndex, v.ofLp s • EuclideanSpace.single s (1 : ℝ)) = v := by
    apply WithLp.ofLp_injective 2
    funext i
    change (EuclideanSpace.proj (𝕜 := ℝ) i) (∑ s : FibreIndex, v.ofLp s • EuclideanSpace.single s (1 : ℝ)) = _
    rw [map_sum]
    simp [map_smul,EuclideanSpace.single_apply,smul_ite]
  conv_lhs => rw [← hv]
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [map_smul,map_smul]
  change (v.ofLp s : ℝ) • matrixEntry r s a = _
  rw [Complex.real_smul]
  ring
private theorem derivative_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : E4 → F) (ha : ContDiff ℝ ∞ a) (j : Fin 4) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ a x (EuclideanSpace.single j (1 : ℝ))) := by
  apply contDiffOn_univ.mp
  exact (ha.contDiffOn.fderiv_of_isOpen isOpen_univ (by simp)).clm_apply contDiffOn_const
private theorem derivative_periodic {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : E4 → F) (ha : ContDiff ℝ ∞ a) (hp : ∀ n x, a (x+lattice n) = a x) (j : Fin 4) :
    ∀ n x, fderiv ℝ a (x+lattice n) (EuclideanSpace.single j (1 : ℝ)) =
      fderiv ℝ a x (EuclideanSpace.single j (1 : ℝ)) := by
  intro n x
  have he : (a ∘ fun y => y+lattice n) = a := funext (hp n)
  have hd := (ha.differentiable (by simp) (x+lattice n)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).add_const (lattice n))
  have h := hd.fderiv
  simp only [id_eq,ContinuousLinearMap.comp_id] at h
  rw [he] at h
  exact (congrArg (fun L : E4 →L[ℝ] F => L (EuclideanSpace.single j (1 : ℝ))) h).symm

private theorem coefficientMultiplier_fourier (a : E4 → End12) (ha : Continuous a)
    (u : H12) (r : FibreIndex) (k : Fin 4 → ℤ) :
    fcRead r k (coefficientMultiplier a ha u) = ∑ s : FibreIndex,
      ∫ z : Torus4, physicalWave k (physicalRead z) * matrixEntry r s (a (physicalRead z)) *
        ((coord s).compLpL 2 Haar4 u) z ∂Haar4 := by
  rw [fcRead_apply,fourier_physical_wave]
  have hall := ae_all_iff.mpr (fun s : FibreIndex => (coord s).coeFn_compLp u)
  calc
    _ = ∫ z : Torus4, ∑ s : FibreIndex,
        physicalWave k (physicalRead z) * matrixEntry r s (a (physicalRead z)) *
          ((coord s).compLpL 2 Haar4 u) z ∂Haar4 := by
      apply integral_congr_ae
      filter_upwards [coefficientMultiplier_value a ha u,hall] with z hz hs
      change physicalWave k (physicalRead z) * coord r (coefficientMultiplier a ha u z) = _
      rw [hz,matrix_component_expansion,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      have hcs : ((coord s).compLpL 2 Haar4 u) z = coord s (u z) := hs s
      rw [hcs]
      change physicalWave k (physicalRead z) * (matrixEntry r s (a (physicalRead z)) * ((u z).ofLp s : ℂ)) =
        physicalWave k (physicalRead z) * matrixEntry r s (a (physicalRead z)) * ((u z).ofLp s : ℂ)
      ring
    _ = _ := by
      apply integral_finset_sum
      intro s _
      exact periodic_test_integrable (fun x => physicalWave k x * matrixEntry r s (a x))
        ((physicalWave_smooth k).continuous.mul ((matrixEntry r s).continuous.comp ha))
        ((coord s).compLpL 2 Haar4 u)
run_cmd recordBoundary "ACTUAL_H1_MATRIX_LEIBNIZ_BEGIN"
private theorem coefficientMultiplier_jet (a : E4 → End12) (ha : ContDiff ℝ ∞ a)
    (hp : ∀ n x, a (x+lattice n) = a x) (u : graph1) (r : FibreIndex) (j : Fin 4) (k : Fin 4 → ℤ) :
    fcRead r k (coefficientMultiplier a ha.continuous (graphDerivative j u) +
      coefficientMultiplier (fun x => fderiv ℝ a x (EuclideanSpace.single j 1))
        ((ha.continuous_fderiv (by simp)).clm_apply continuous_const) (read0 u)) =
      frequency j k * fcRead r k (coefficientMultiplier a ha.continuous (read0 u)) := by
  rw [map_add,coefficientMultiplier_fourier,coefficientMultiplier_fourier,coefficientMultiplier_fourier,
    ← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  let c : E4 → ℂ := fun x => matrixEntry r s (a x)
  have hc : ContDiff ℝ ∞ c := (matrixEntry r s).contDiff.comp ha
  have hpc : ∀ n x, c (x+lattice n) = c x := by intro n x; dsimp only [c]; rw [hp]
  have hd (x : E4) : fderiv ℝ c x (EuclideanSpace.single j 1) =
      matrixEntry r s (fderiv ℝ a x (EuclideanSpace.single j 1)) := by
    have h := (matrixEntry r s).hasFDerivAt.comp x (ha.differentiable (by simp) x).hasFDerivAt
    change (fderiv ℝ (matrixEntry r s ∘ a) x) (EuclideanSpace.single j 1) = _
    rw [h.fderiv]
    rfl
  have h := scalar_coefficient_leibniz c hc hpc
    ((coord s).compLpL 2 Haar4 (read0 u)) ((coord s).compLpL 2 Haar4 (graphDerivative j u)) j
    (fun k => ((graph1_mem _).mp u.property) s j k) k
  simpa only [hd,c] using h
private def multiplicationSlots (a : E4 → End12) (ha : ContDiff ℝ ∞ a) : graph1 →L[ℝ] W1 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : FirstSlots => H12)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun s : FirstSlots => s.elim
      ((coefficientMultiplier a ha.continuous).comp read0)
      (fun j => (coefficientMultiplier a ha.continuous).comp (graphDerivative j) +
        (coefficientMultiplier (fun x => fderiv ℝ a x (EuclideanSpace.single j 1))
          ((ha.continuous_fderiv (by simp)).clm_apply continuous_const)).comp read0))
private theorem multiplicationSlots_mem (a : E4 → End12) (ha : ContDiff ℝ ∞ a)
    (hp : ∀ n x, a (x+lattice n) = a x) (u : graph1) : multiplicationSlots a ha u ∈ graph1 := by
  rw [graph1_mem]
  exact coefficientMultiplier_jet a ha hp u
private def graphMultiplier (a : E4 → End12) (ha : ContDiff ℝ ∞ a)
    (hp : ∀ n x, a (x+lattice n) = a x) : graph1 →L[ℝ] graph1 :=
  (multiplicationSlots a ha).codRestrict graph1 (multiplicationSlots_mem a ha hp)
private theorem graphMultiplier_values (a : E4 → End12) (ha : ContDiff ℝ ∞ a)
    (hp : ∀ n x, a (x+lattice n) = a x) (u : graph1) :
    read0 (graphMultiplier a ha hp u) = coefficientMultiplier a ha.continuous (read0 u) ∧
      ∀ j : Fin 4, graphDerivative j (graphMultiplier a ha hp u) =
        coefficientMultiplier a ha.continuous (graphDerivative j u) +
          coefficientMultiplier (fun x => fderiv ℝ a x (EuclideanSpace.single j 1))
            ((ha.continuous_fderiv (by simp)).clm_apply continuous_const) (read0 u) :=
  ⟨rfl,fun _ => rfl⟩
end PeriodicProducts



section AdjointPairing
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
private def adjointReal : End12 →L[ℝ] End12 := ContinuousLinearMap.adjoint.toContinuousLinearMap
private theorem adjointReal_apply (a : End12) : adjointReal a = a.adjoint := rfl
private theorem adjoint_derivative (a : E4 → End12) (ha : ContDiff ℝ ∞ a) (x : E4) (j : Fin 4) :
    fderiv ℝ (fun x => (a x).adjoint) x (EuclideanSpace.single j 1) =
      (fderiv ℝ a x (EuclideanSpace.single j 1)).adjoint := by
  have h := adjointReal.hasFDerivAt.comp x (ha.differentiable (by simp) x).hasFDerivAt
  change (fderiv ℝ (adjointReal ∘ a) x) (EuclideanSpace.single j 1) = _
  rw [h.fderiv]
  rfl
private theorem coefficientMultiplier_adjoint (a : E4 → End12) (ha : Continuous a) (f g : H12) :
    inner ℝ (coefficientMultiplier a ha f) g =
      inner ℝ f (coefficientMultiplier (fun x => (a x).adjoint) (adjointReal.continuous.comp ha) g) := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coefficientMultiplier_value a ha f,
    coefficientMultiplier_value (fun x => (a x).adjoint) (adjointReal.continuous.comp ha) g] with z hf hg
  rw [hf,hg]
  exact (adjoint_inner_right (a (physicalRead z)) (f z) (g z)).symm
private def adjointGraphMultiplier (a : E4 → End12) (ha : ContDiff ℝ ∞ a)
    (hp : ∀ n x, a (x+lattice n) = a x) : graph1 →L[ℝ] graph1 :=
  graphMultiplier (fun x => (a x).adjoint) (adjointReal.contDiff.comp ha)
    (by intro n x; rw [hp])
private theorem adjointGraphMultiplier_read (a : E4 → End12) (ha : ContDiff ℝ ∞ a)
    (hp : ∀ n x, a (x+lattice n) = a x) (v : graph1) :
    read0 (adjointGraphMultiplier a ha hp v) =
      coefficientMultiplier (fun x => (a x).adjoint) (adjointReal.continuous.comp ha.continuous) (read0 v) := rfl
private theorem adjointGraphMultiplier_derivative (a : E4 → End12) (ha : ContDiff ℝ ∞ a)
    (hp : ∀ n x, a (x+lattice n) = a x) (v : graph1) (j : Fin 4) :
    graphDerivative j (adjointGraphMultiplier a ha hp v) =ᵐ[Haar4] fun z =>
      (a (physicalRead z)).adjoint (graphDerivative j v z) +
        (fderiv ℝ a (physicalRead z) (EuclideanSpace.single j 1)).adjoint (read0 v z) := by
  let astar : E4 → End12 := fun x => (a x).adjoint
  have has : ContDiff ℝ ∞ astar := adjointReal.contDiff.comp ha
  have hps : ∀ n x, astar (x+lattice n) = astar x := by intro n x; dsimp only [astar]; rw [hp]
  have he := (graphMultiplier_values astar has hps v).2 j
  change graphDerivative j (graphMultiplier astar has hps v) =ᵐ[Haar4] _
  rw [he]
  filter_upwards [coefficientMultiplier_value astar has.continuous (graphDerivative j v),
    coefficientMultiplier_value (fun x => fderiv ℝ astar x (EuclideanSpace.single j 1))
      ((has.continuous_fderiv (by simp)).clm_apply continuous_const) (read0 v),
    Lp.coeFn_add (coefficientMultiplier astar has.continuous (graphDerivative j v))
      (coefficientMultiplier (fun x => fderiv ℝ astar x (EuclideanSpace.single j 1))
        ((has.continuous_fderiv (by simp)).clm_apply continuous_const) (read0 v))] with z hma hmb hs
  rw [hs]
  change coefficientMultiplier astar has.continuous (graphDerivative j v) z +
    coefficientMultiplier (fun x => fderiv ℝ astar x (EuclideanSpace.single j 1))
      ((has.continuous_fderiv (by simp)).clm_apply continuous_const) (read0 v) z = _
  rw [hma,hmb]
  change (a (physicalRead z)).adjoint (graphDerivative j v z) +
    fderiv ℝ (fun x => (a x).adjoint) (physicalRead z) (EuclideanSpace.single j 1) (read0 v z) = _
  rw [adjoint_derivative a ha]

run_cmd recordBoundary "ACTUAL_FORMAL_ADJOINT_DECOMPOSITION_BEGIN"
private theorem periodicFormalAdjoint_decomposition (A : Fin 4 → E4 → End12)
    (hA : ∀ j, ContDiff ℝ ∞ (A j)) (hpA : ∀ j n x, A j (x+lattice n) = A j x)
    (B : E4 → End12) (hB : Continuous B) (v : graph1) :
    periodicFormalAdjoint A hA B hB v =
      coefficientMultiplier (fun x => (B x).adjoint) (adjointReal.continuous.comp hB) (read0 v) -
        ∑ j : Fin 4, graphDerivative j (adjointGraphMultiplier (A j) (hA j) (hpA j) v) := by
  let D (j : Fin 4) : H12 := graphDerivative j (adjointGraphMultiplier (A j) (hA j) (hpA j) v)
  have hd := ae_all_iff.mpr (fun j : Fin 4 => adjointGraphMultiplier_derivative (A j) (hA j) (hpA j) v j)
  apply Lp.ext
  filter_upwards [periodicFormalAdjoint_value A hA B hB v,
    coefficientMultiplier_value (fun x => (B x).adjoint) (adjointReal.continuous.comp hB) (read0 v),
    hd,Lp.coeFn_fun_finsetSum Finset.univ D,
    Lp.coeFn_sub (coefficientMultiplier (fun x => (B x).adjoint) (adjointReal.continuous.comp hB) (read0 v))
      (∑ j : Fin 4, D j)] with z hp hb hd hs hsub
  change periodicFormalAdjoint A hA B hB v z =
    (coefficientMultiplier (fun x => (B x).adjoint) (adjointReal.continuous.comp hB) (read0 v) -
      ∑ j : Fin 4, D j) z
  rw [hp,hsub]
  change -(∑ j : Fin 4, (A j (physicalRead z)).adjoint ((v : W1).ofLp (some j) z)) +
    ((B (physicalRead z)).adjoint - ∑ j : Fin 4,
      (fderiv ℝ (A j) (physicalRead z) (EuclideanSpace.single j (1 : ℝ))).adjoint) (read0 v z) =
    coefficientMultiplier (fun x => (B x).adjoint) (adjointReal.continuous.comp hB) (read0 v) z - (∑ j : Fin 4, D j) z
  rw [hb,hs]
  have hd' (j : Fin 4) : D j z = (A j (physicalRead z)).adjoint (graphDerivative j v z) +
      (fderiv ℝ (A j) (physicalRead z) (EuclideanSpace.single j (1 : ℝ))).adjoint (read0 v z) := hd j
  simp_rw [hd']
  simp only [ContinuousLinearMap.sub_apply,_root_.sum_apply,Finset.sum_add_distrib]
  change -(∑ j : Fin 4, (A j (physicalRead z)).adjoint (graphDerivative j v z)) +
    ((B (physicalRead z)).adjoint (read0 v z) - ∑ j : Fin 4,
      (fderiv ℝ (A j) (physicalRead z) (EuclideanSpace.single j (1 : ℝ))).adjoint (read0 v z)) = _
  abel

run_cmd recordBoundary "ACTUAL_P_PSTAR_INTEGRATION_BY_PARTS_BEGIN"
private theorem periodicDifferential_integration_by_parts (A : Fin 4 → E4 → End12)
    (hA : ∀ j, ContDiff ℝ ∞ (A j)) (hpA : ∀ j n x, A j (x+lattice n) = A j x)
    (B : E4 → End12) (hB : Continuous B) (u v : graph1) :
    inner ℝ (periodicDifferential A (fun j => (hA j).continuous) B hB u) (read0 v) =
      inner ℝ (read0 u) (periodicFormalAdjoint A hA B hB v) := by
  change inner ℝ ((∑ j : Fin 4, coefficientMultiplier (A j) (hA j).continuous (graphDerivative j u)) +
    coefficientMultiplier B hB (read0 u)) (read0 v) = _
  rw [inner_add_left,sum_inner,periodicFormalAdjoint_decomposition A hA hpA B hB v,
    inner_sub_right,inner_sum,coefficientMultiplier_adjoint B hB]
  have hterm (j : Fin 4) :
      inner ℝ (coefficientMultiplier (A j) (hA j).continuous (graphDerivative j u)) (read0 v) =
        -inner ℝ (read0 u) (graphDerivative j (adjointGraphMultiplier (A j) (hA j) (hpA j) v)) := by
    rw [coefficientMultiplier_adjoint]
    rw [← adjointGraphMultiplier_read (A j) (hA j) (hpA j) v]
    exact graphDerivative_integration_by_parts u _ j
  simp_rw [hterm]
  rw [Finset.sum_neg_distrib]
  abel
end AdjointPairing



section FlatFourierEnergy
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
private abbrev CC12 := EuclideanSpace ℂ FibreIndex
private def flatComplexBlock (ξ : Fin 4 → ℝ) (v : CC12) : CC12 := WithLp.toLp 2 fun r =>
  (Fin.cases (-1 : ℝ) (fun _ : Fin 3 => 1) r.2 : ℂ) *
    ∑ i : Fin 4, (flatSymbol ξ r.2 i : ℂ) * v.ofLp (r.1,i)
run_cmd recordBoundary "COMPLEX_FLAT_SYMBOL_NORM_BEGIN"
set_option maxHeartbeats 500000 in
private theorem flatComplexBlock_norm (ξ : Fin 4 → ℝ) (v : CC12) :
    ‖flatComplexBlock ξ v‖ ^ 2 = (∑ j : Fin 4, (ξ j) ^ 2) * ‖v‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  simp only [flatComplexBlock,WithLp.ofLp_toLp,Complex.sq_norm,Complex.normSq_apply]
  norm_num [flatSymbol,Fin.sum_univ_succ,Matrix.of_apply,Complex.mul_re,Complex.mul_im,
    Complex.add_re,Complex.add_im,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im]
  ring
private def coefficientVector (f : H12) (k : Fin 4 → ℤ) : CC12 := WithLp.toLp 2 fun r => fcRead r k f
run_cmd recordBoundary "VECTOR_FOURIER_PARSEVAL_BEGIN"
private theorem coefficientVector_parseval (f : H12) :
    HasSum (fun k : Fin 4 → ℤ => ‖coefficientVector f k‖ ^ 2) (‖f‖ ^ 2) := by
  have hcoord (r : FibreIndex) : HasSum (fun k : Fin 4 → ℤ => ‖fcRead r k f‖ ^ 2)
      (‖(coord r).compLpL 2 Haar4 f‖ ^ 2) := by
    have h := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
      (UnitAddTorus.mFourierBasis.repr ((coord r).compLpL 2 Haar4 f))
    simp only [ENNReal.toReal_ofNat,Real.rpow_two,LinearIsometryEquiv.norm_map,
      UnitAddTorus.mFourierBasis_repr,← scalarCoeff_apply,scalarCoeff_coord] at h
    exact h
  have h := hasSum_sum (fun r (_ : r ∈ (Finset.univ : Finset FibreIndex)) => hcoord r)
  rw [← norm_sq_coordinates] at h
  convert h using 1
  funext k
  exact PiLp.norm_sq_eq_of_L2 _ _
private theorem scalar_constant_multiplier_fourier (a : End12) (u : H12) (r : FibreIndex) (k : Fin 4 → ℤ) :
    fcRead r k (coefficientMultiplier (fun _ : E4 => a) continuous_const u) =
      ∑ s : FibreIndex, matrixEntry r s a * fcRead s k u := by
  rw [coefficientMultiplier_fourier]
  apply Finset.sum_congr rfl
  intro s _
  rw [← scalarCoeff_coord,scalarCoeff_apply,fourier_physical_wave,← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by ring

private theorem rowFlip_cast (t : Fin 4) :
    ((Fin.cases (-1 : ℝ) (fun _ : Fin 3 => 1) t : ℝ) : ℂ) =
      Fin.cases (-1 : ℂ) (fun _ : Fin 3 => 1) t := by
  refine Fin.cases ?_ (fun _ => ?_) t <;> simp only [Fin.cases_zero,Fin.cases_succ,Complex.ofReal_neg,Complex.ofReal_one]
private theorem matrixEntry_principal_identity (j : Fin 4) (c d : Fin 3) (r i : Fin 4) :
    matrixEntry (c,r) (d,i) (principalCoefficient 1 j) =
      if c = d then ((Fin.cases (-1 : ℝ) (fun _ : Fin 3 => 1) r *
        flatSymbol (Pi.single j (1 : ℝ) : Fin 4 → ℝ) r i : ℝ) : ℂ) else 0 := by
  rw [matrixEntry_apply]
  change (((principalCoefficient 1 j (EuclideanSpace.single (d,i) (1 : ℝ))).ofLp (c,r) : ℝ) : ℂ) = _
  rw [principal_identity_component]
  by_cases h : c = d
  · subst d
    simp [EuclideanSpace.single_apply,Prod.mk.injEq]
  · simp [EuclideanSpace.single_apply,Prod.mk.injEq,h,Ne.symm h]
private def flatDifferential : graph1 →L[ℝ] H12 :=
  ∑ j : Fin 4, (coefficientMultiplier (fun _ : E4 => principalCoefficient 1 j) continuous_const).comp (graphDerivative j)
private theorem flatDifferential_value (u : graph1) : flatDifferential u =ᵐ[Haar4]
    fun z => ∑ j : Fin 4, principalCoefficient 1 j (graphDerivative j u z) := by
  have hall := ae_all_iff.mpr (fun j : Fin 4 => coefficientMultiplier_value
    (fun _ : E4 => principalCoefficient 1 j) continuous_const (graphDerivative j u))
  have hsum := Lp.coeFn_fun_finsetSum Finset.univ (fun j : Fin 4 =>
    coefficientMultiplier (fun _ : E4 => principalCoefficient 1 j) continuous_const (graphDerivative j u))
  change (∑ j : Fin 4, coefficientMultiplier (fun _ : E4 => principalCoefficient 1 j) continuous_const
    (graphDerivative j u)) =ᵐ[Haar4] _
  filter_upwards [hall,hsum] with z hj hs
  rw [hs]
  exact Finset.sum_congr rfl (fun j _ => hj j)
private theorem flatSymbol_complex_linear (k : Fin 4 → ℤ) (r i : Fin 4) :
    (∑ j : Fin 4, (k j : ℂ) * (flatSymbol (Pi.single j (1 : ℝ) : Fin 4 → ℝ) r i : ℂ)) =
      (flatSymbol (fun j => (k j : ℝ)) r i : ℂ) := by
  have h := congrArg (fun t : ℝ => (t : ℂ)) (flatSymbol_linear (fun j => (k j : ℝ)) r i)
  simpa only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_intCast] using h
run_cmd recordBoundary "ACTUAL_FLAT_L2_SYMBOL_BEGIN"
private theorem flatDifferential_fourier (u : graph1) (k : Fin 4 → ℤ) :
    coefficientVector (flatDifferential u) k =
      Complex.I • flatComplexBlock (fun j => (k j : ℝ)) (coefficientVector (read0 u) k) := by
  apply WithLp.ofLp_injective 2
  funext r
  obtain ⟨c,t⟩ := r
  change fcRead (c,t) k (flatDifferential u) =
    Complex.I * ((Fin.cases (-1 : ℝ) (fun _ : Fin 3 => 1) t : ℂ) *
      ∑ i : Fin 4, (flatSymbol (fun j => (k j : ℝ)) t i : ℂ) * fcRead (c,i) k (read0 u))
  change fcRead (c,t) k (∑ j : Fin 4, coefficientMultiplier
    (fun _ : E4 => principalCoefficient 1 j) continuous_const (graphDerivative j u)) = _
  rw [map_sum]
  simp_rw [scalar_constant_multiplier_fourier]
  have hsum (j : Fin 4) :
      (∑ s : FibreIndex, matrixEntry (c,t) s (principalCoefficient 1 j) * fcRead s k (graphDerivative j u)) =
        ∑ i : Fin 4, ((Fin.cases (-1 : ℝ) (fun _ : Fin 3 => 1) t : ℂ) *
          (flatSymbol (Pi.single j (1 : ℝ) : Fin 4 → ℝ) t i : ℂ)) *
          (frequency j k * fcRead (c,i) k (read0 u)) := by
    simp_rw [show ∀ s : FibreIndex, fcRead s k (graphDerivative j u) = frequency j k * fcRead s k (read0 u)
      from fun s => ((graph1_mem _).mp u.property) s j k]
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    simp only [matrixEntry_principal_identity,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    simp only [Complex.ofReal_mul,rowFlip_cast,Complex.ofReal_neg,Complex.ofReal_one]
  simp_rw [hsum]
  calc
    _ = Complex.I * ((Fin.cases (-1 : ℝ) (fun _ : Fin 3 => 1) t : ℂ) *
        ∑ i : Fin 4, (∑ j : Fin 4, (k j : ℂ) *
          (flatSymbol (Pi.single j (1 : ℝ) : Fin 4 → ℝ) t i : ℂ)) * fcRead (c,i) k (read0 u)) := by
      simp only [Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [frequency]
      ring
    _ = _ := by simp_rw [flatSymbol_complex_linear]
private theorem graphDerivative_fourier_vector (u : graph1) (j : Fin 4) (k : Fin 4 → ℤ) :
    coefficientVector (graphDerivative j u) k = frequency j k • coefficientVector (read0 u) k := by
  apply WithLp.ofLp_injective 2
  funext r
  exact ((graph1_mem _).mp u.property) r j k
run_cmd recordBoundary "ACTUAL_FLAT_L2_ENERGY_BEGIN"
private theorem flatDifferential_energy (u : graph1) :
    ∑ j : Fin 4, ‖graphDerivative j u‖ ^ 2 = ‖flatDifferential u‖ ^ 2 := by
  have hgrad := hasSum_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 4))) =>
    coefficientVector_parseval (graphDerivative j u))
  have hflat := coefficientVector_parseval (flatDifferential u)
  have hpoint (k : Fin 4 → ℤ) :
      (∑ j : Fin 4, ‖coefficientVector (graphDerivative j u) k‖ ^ 2) =
        ‖coefficientVector (flatDifferential u) k‖ ^ 2 := by
    rw [flatDifferential_fourier,norm_smul,Complex.norm_I,one_mul,flatComplexBlock_norm]
    simp only [graphDerivative_fourier_vector,norm_smul,frequency,norm_mul,Complex.norm_I,one_mul,
      Complex.norm_intCast,mul_pow]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [sq_abs]
  exact hgrad.unique (hflat.congr_fun hpoint)

private def timeSign (j : Fin 4) : ℝ := if j = 0 then 1 else -1
private theorem rowFlip_eq_if (r : Fin 4) : Fin.cases (-1 : ℝ) (fun _ : Fin 3 => 1) r = if r = 0 then (-1 : ℝ) else (1 : ℝ) := by
  refine Fin.cases ?_ (fun q => ?_) r
  · simp only [Fin.cases_zero,if_pos rfl,if_true]
  · simp only [Fin.cases_succ,Fin.succ_ne_zero,if_false]
run_cmd recordBoundary "ACTUAL_FLAT_ADJOINT_SYMBOL_BEGIN"
private theorem principal_identity_adjoint (j : Fin 4) :
    (principalCoefficient 1 j).adjoint = timeSign j • principalCoefficient 1 j := by
  apply Eq.symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  change inner ℝ (timeSign j • principalCoefficient 1 j x) y = inner ℝ x (principalCoefficient 1 j y)
  rw [real_inner_smul_left,PiLp.inner_apply,PiLp.inner_apply,Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  simp only [principal_identity_component,RCLike.inner_apply,star_trivial]
  fin_cases j <;> norm_num [timeSign,flatSymbol,Fin.sum_univ_succ,Pi.single_apply,rowFlip_eq_if,Matrix.of_apply] <;> ring

private def weightedFlatDifferential (σ : Fin 4 → ℝ) : graph1 →L[ℝ] H12 :=
  ∑ j : Fin 4, (coefficientMultiplier (fun _ : E4 => σ j • principalCoefficient 1 j) continuous_const).comp (graphDerivative j)
private theorem weightedFlatDifferential_value (σ : Fin 4 → ℝ) (u : graph1) :
    weightedFlatDifferential σ u =ᵐ[Haar4] fun z => ∑ j : Fin 4, (σ j • principalCoefficient 1 j) (graphDerivative j u z) := by
  have hall := ae_all_iff.mpr (fun j : Fin 4 => coefficientMultiplier_value
    (fun _ : E4 => σ j • principalCoefficient 1 j) continuous_const (graphDerivative j u))
  have hsum := Lp.coeFn_fun_finsetSum Finset.univ (fun j : Fin 4 =>
    coefficientMultiplier (fun _ : E4 => σ j • principalCoefficient 1 j) continuous_const (graphDerivative j u))
  change (∑ j : Fin 4, coefficientMultiplier (fun _ : E4 => σ j • principalCoefficient 1 j) continuous_const
    (graphDerivative j u)) =ᵐ[Haar4] _
  filter_upwards [hall,hsum] with z hj hs
  rw [hs]
  exact Finset.sum_congr rfl (fun j _ => hj j)
run_cmd recordBoundary "SIGNED_FLAT_FOURIER_SYMBOL_BEGIN"
private theorem weightedFlatDifferential_fourier (σ : Fin 4 → ℝ) (u : graph1) (k : Fin 4 → ℤ) :
    coefficientVector (weightedFlatDifferential σ u) k =
      Complex.I • flatComplexBlock (fun j => σ j * (k j : ℝ)) (coefficientVector (read0 u) k) := by
  apply WithLp.ofLp_injective 2
  funext r
  obtain ⟨c,t⟩ := r
  change fcRead (c,t) k (weightedFlatDifferential σ u) =
    Complex.I * ((Fin.cases (-1 : ℝ) (fun _ : Fin 3 => 1) t : ℂ) *
      ∑ i : Fin 4, (flatSymbol (fun j => σ j * (k j : ℝ)) t i : ℂ) * fcRead (c,i) k (read0 u))
  change fcRead (c,t) k (∑ j : Fin 4, coefficientMultiplier
    (fun _ : E4 => σ j • principalCoefficient 1 j) continuous_const (graphDerivative j u)) = _
  rw [map_sum]
  simp_rw [scalar_constant_multiplier_fourier,map_smul,Complex.real_smul]
  have hsum (j : Fin 4) :
      (∑ s : FibreIndex, ((σ j : ℂ) * matrixEntry (c,t) s (principalCoefficient 1 j)) * fcRead s k (graphDerivative j u)) =
        ∑ i : Fin 4, ((σ j : ℂ) * ((Fin.cases (-1 : ℝ) (fun _ : Fin 3 => 1) t : ℂ) *
          (flatSymbol (Pi.single j (1 : ℝ) : Fin 4 → ℝ) t i : ℂ))) *
          (frequency j k * fcRead (c,i) k (read0 u)) := by
    simp_rw [show ∀ s : FibreIndex, fcRead s k (graphDerivative j u) = frequency j k * fcRead s k (read0 u)
      from fun s => ((graph1_mem _).mp u.property) s j k]
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    simp only [matrixEntry_principal_identity,mul_ite,ite_mul,mul_zero,zero_mul,
      Finset.sum_ite_eq,Finset.mem_univ,if_true,Complex.ofReal_mul,rowFlip_cast,Complex.ofReal_neg,Complex.ofReal_one]
  simp_rw [hsum]
  have hlinear (i : Fin 4) :
      (∑ j : Fin 4, (σ j : ℂ) * (k j : ℂ) * (flatSymbol (Pi.single j (1 : ℝ) : Fin 4 → ℝ) t i : ℂ)) =
        (flatSymbol (fun j => σ j * (k j : ℝ)) t i : ℂ) := by
    have h := congrArg (fun a : ℝ => (a : ℂ)) (flatSymbol_linear (fun j => σ j * (k j : ℝ)) t i)
    simpa only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_intCast] using h
  calc
    _ = Complex.I * ((Fin.cases (-1 : ℝ) (fun _ : Fin 3 => 1) t : ℂ) *
        ∑ i : Fin 4, (∑ j : Fin 4, (σ j : ℂ) * (k j : ℂ) *
          (flatSymbol (Pi.single j (1 : ℝ) : Fin 4 → ℝ) t i : ℂ)) * fcRead (c,i) k (read0 u)) := by
      simp only [Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [frequency]
      ring
    _ = _ := by simp_rw [hlinear]
private theorem weightedFlatDifferential_energy (σ : Fin 4 → ℝ) (hσ : ∀ j, σ j ^ 2 = 1) (u : graph1) :
    ∑ j : Fin 4, ‖graphDerivative j u‖ ^ 2 = ‖weightedFlatDifferential σ u‖ ^ 2 := by
  have hgrad := hasSum_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 4))) =>
    coefficientVector_parseval (graphDerivative j u))
  have hflat := coefficientVector_parseval (weightedFlatDifferential σ u)
  have hpoint (k : Fin 4 → ℤ) :
      (∑ j : Fin 4, ‖coefficientVector (graphDerivative j u) k‖ ^ 2) =
        ‖coefficientVector (weightedFlatDifferential σ u) k‖ ^ 2 := by
    rw [weightedFlatDifferential_fourier,norm_smul,Complex.norm_I,one_mul,flatComplexBlock_norm]
    simp only [graphDerivative_fourier_vector,norm_smul,frequency,norm_mul,Complex.norm_I,one_mul,
      Complex.norm_intCast,mul_pow,hσ,one_mul]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [sq_abs]
  exact hgrad.unique (hflat.congr_fun hpoint)
private def flatAdjointDifferential : graph1 →L[ℝ] H12 := weightedFlatDifferential (fun j => -timeSign j)
private theorem flatAdjointDifferential_energy (u : graph1) :
    ∑ j : Fin 4, ‖graphDerivative j u‖ ^ 2 = ‖flatAdjointDifferential u‖ ^ 2 := by
  apply weightedFlatDifferential_energy
  intro j
  by_cases h : j = 0 <;> simp [timeSign,h]
private theorem flatAdjointDifferential_value (u : graph1) : flatAdjointDifferential u =ᵐ[Haar4]
    fun z => ∑ j : Fin 4, (-(principalCoefficient 1 j).adjoint) (graphDerivative j u z) := by
  filter_upwards [weightedFlatDifferential_value (fun j => -timeSign j) u] with z hz
  exact hz.trans (Finset.sum_congr rfl fun j _ => by
    rw [principal_identity_adjoint]
    exact congrArg (fun L : End12 => L (graphDerivative j u z))
      (_root_.neg_smul (timeSign j) (principalCoefficient 1 j)))
end FlatFourierEnergy



section PhysicalSmoothCore
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
run_cmd recordBoundary "ACTUAL_PERIODIZATION_DERIVATIVE_BEGIN"
private theorem periodize_derivative {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E4 → F) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (x : E4) (j : Fin 4) :
    fderiv ℝ (periodize f) x (EuclideanSpace.single j (1 : ℝ)) =
      periodize (fun y => fderiv ℝ f y (EuclideanSpace.single j (1 : ℝ))) x := by
  classical
  obtain ⟨s,hs⟩ := periodize_local_finite hc x
  have hshift (n : Fin 4 → ℤ) : HasFDerivAt (fun y => f (y+lattice n))
      (fderiv ℝ f (x+lattice n)) x := by
    have h := (hf.differentiable (by simp) (x+lattice n)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).add_const (lattice n))
    simpa only [Function.comp_def,id_eq,ContinuousLinearMap.comp_id] using h
  have he : periodize f =ᶠ[𝓝 x] (fun y => ∑ n ∈ s, f (y+lattice n)) := by
    filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1)] with y hy
    exact tsum_eq_sum (hs y hy)
  have hder := (HasFDerivAt.fun_sum (fun n (_ : n ∈ s) => hshift n)).congr_of_eventuallyEq he
  have hz (n : Fin 4 → ℤ) (hn : n ∉ s) : fderiv ℝ f (x+lattice n) = 0 := by
    have hzero : (fun y => f (y+lattice n)) =ᶠ[𝓝 x] (fun _ => (0 : F)) := by
      filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1)] with y hy
      exact hs y hy n hn
    exact (hshift n).unique ((hasFDerivAt_const (0 : F) x).congr_of_eventuallyEq hzero)
  rw [hder.fderiv]
  change (∑ n ∈ s, fderiv ℝ f (x+lattice n)) (EuclideanSpace.single j 1) = _
  rw [_root_.sum_apply]
  apply Eq.symm
  exact tsum_eq_sum (fun n hn => by
    change fderiv ℝ f (x+lattice n) (EuclideanSpace.single j 1) = 0
    rw [hz n hn]; rfl)
private theorem compact_periodize_graph (f : E4 → C12) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ openBox) :
    ∃ u : graph1, read0 u =ᵐ[Haar4] f ∘ physicalRead ∧
      ∀ j : Fin 4, graphDerivative j u =ᵐ[Haar4]
        fun z => fderiv ℝ f (physicalRead z) (EuclideanSpace.single j (1 : ℝ)) := by
  let fp := periodize f
  have hfp : ContDiff ℝ ∞ fp := periodize_contDiff hf hc
  have hpp : ∀ n x, fp (x+lattice n) = fp x := periodize_periodic f
  let u := smoothGraph1 fp hfp hpp
  have hv := smoothGraph1_values fp hfp hpp
  refine ⟨u,?_,?_⟩
  · filter_upwards [hv.1] with z hz
    exact hz.trans (periodize_closedBox ((subset_tsupport f).trans hs) (physicalRead_in_closed z))
  · intro j
    filter_upwards [hv.2 j] with z hz
    change graphDerivative j u z = _
    rw [hz,periodize_derivative f hf hc]
    exact periodize_closedBox
      ((subset_tsupport _).trans ((tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single j (1 : ℝ))).trans hs))
      (physicalRead_in_closed z)

run_cmd recordBoundary "ACTUAL_PHYSICAL_OPERATOR_CORE_BEGIN"
private theorem physical_operator_core (U : Set E4) (hUbox : U ⊆ openBox) (θ : E4 → ℝ)
    (a0 : Fin 4 → End12) (Aphys : Fin 4 → E4 → End12) (lower : E4 → End12)
    (Aper : Fin 4 → E4 → End12) (hAper : ∀ j, Continuous (Aper j))
    (Bper : E4 → End12) (hBper : Continuous Bper)
    (hmatch : ∀ x ∈ closedBox, (∀ j, Aper j x = a0 j + θ x • (Aphys j x-a0 j)) ∧ Bper x = θ x • lower x)
    (f : E4 → C12) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ interior {x | θ x = 1} ∩ U) :
    ∃ u : graph1, read0 u =ᵐ[Haar4] f ∘ physicalRead ∧
      (∀ j : Fin 4, graphDerivative j u =ᵐ[Haar4]
        fun z => fderiv ℝ f (physicalRead z) (EuclideanSpace.single j (1 : ℝ))) ∧
      periodicDifferential Aper hAper Bper hBper u =ᵐ[Haar4] fun z =>
        (∑ j : Fin 4, Aphys j (physicalRead z) (fderiv ℝ f (physicalRead z) (EuclideanSpace.single j (1 : ℝ)))) +
          lower (physicalRead z) (f (physicalRead z)) := by
  obtain ⟨u,hu,hdu⟩ := compact_periodize_graph f hf hc (fun x hx => hUbox (hs hx).2)
  refine ⟨u,hu,hdu,?_⟩
  have hd := ae_all_iff.mpr hdu
  filter_upwards [periodicDifferential_value Aper hAper Bper hBper u,hu,hd] with z hp hj hd
  rw [hp]
  change (∑ j : Fin 4, Aper j (physicalRead z) (graphDerivative j u z)) + Bper (physicalRead z) (read0 u z) = _
  simp_rw [hd]
  rw [hj]
  change (∑ j : Fin 4, Aper j (physicalRead z) (fderiv ℝ f (physicalRead z) (EuclideanSpace.single j (1 : ℝ)))) +
    Bper (physicalRead z) (f (physicalRead z)) = _
  by_cases hx : physicalRead z ∈ tsupport f
  · have hθmem : physicalRead z ∈ {x : E4 | θ x = 1} :=
      (interior_subset (s := {x : E4 | θ x = 1})) (hs hx).1
    have hθ : θ (physicalRead z) = 1 := hθmem
    have hA (j : Fin 4) : Aper j (physicalRead z) = Aphys j (physicalRead z) := by
      rw [(hmatch (physicalRead z) (physicalRead_in_closed z)).1 j,hθ,one_smul]
      abel
    have hB : Bper (physicalRead z) = lower (physicalRead z) := by
      rw [(hmatch (physicalRead z) (physicalRead_in_closed z)).2,hθ,one_smul]
    simp only [hA,hB]
  · have hzero : f (physicalRead z) = 0 := image_eq_zero_of_notMem_tsupport hx
    have hdf : fderiv ℝ f (physicalRead z) = 0 := fderiv_of_notMem_tsupport ℝ hx
    simp only [hzero,hdf,zero_apply,map_zero,Finset.sum_const_zero,add_zero]
end PhysicalSmoothCore



section RealFourierReconstruction
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
private def inverseFourier (c : (Fin 4 → ℤ) → ℂ) (hc : Memℓp c 2) : HC :=
  UnitAddTorus.mFourierBasis.repr.symm ⟨c,hc⟩
private theorem inverseFourier_coeff (c : (Fin 4 → ℤ) → ℂ) (hc : Memℓp c 2) (k : Fin 4 → ℤ) :
    scalarCoeff k (inverseFourier c hc) = c k := by
  rw [scalarCoeff_apply,← UnitAddTorus.mFourierBasis_repr]
  change (UnitAddTorus.mFourierBasis.repr
    (UnitAddTorus.mFourierBasis.repr.symm (⟨c,hc⟩ : lp (fun _ : Fin 4 → ℤ => ℂ) 2))) k = _
  rw [LinearIsometryEquiv.apply_symm_apply]
private theorem scalarReal_of_symmetry (f : HC)
    (hs : ∀ k : Fin 4 → ℤ, (starRingEnd ℂ) (scalarCoeff (-k) f) = scalarCoeff k f) : scalarReal f = f := by
  apply UnitAddTorus.mFourierBasis.repr.injective
  ext k
  simp only [UnitAddTorus.mFourierBasis_repr]
  rw [← scalarCoeff_apply,← scalarCoeff_apply,scalarCoeff_real,hs]
  apply Complex.ext <;> simp [Complex.smul_re,Complex.smul_im] <;> ring
private def packFamily (c : FibreIndex → HC) : H12 := ∑ r : FibreIndex, (packReal r).compLpL 2 Haar4 (c r)
private theorem coord_packLp (r s : FibreIndex) (f : HC) :
    (coord s).compLpL 2 Haar4 ((packReal r).compLpL 2 Haar4 f) =
      if s = r then scalarReal f else 0 := by
  classical
  by_cases h : s = r
  · subst r
    rw [if_pos rfl]
    apply Lp.ext
    filter_upwards [(coord s).coeFn_compLp ((packReal s).compLp f), (packReal s).coeFn_compLp f,
      (Complex.ofRealCLM.comp Complex.reCLM).coeFn_compLp f] with z ha hb hc
    change ((coord s).compLp ((packReal s).compLp f)) z =
      ((Complex.ofRealCLM.comp Complex.reCLM).compLp f) z
    rw [ha,hb,hc,coord_packReal,if_pos rfl]
    rfl
  · rw [if_neg h]
    apply Lp.ext
    filter_upwards [(coord s).coeFn_compLp ((packReal r).compLp f), (packReal r).coeFn_compLp f,
      Lp.coeFn_zero ℂ 2 Haar4] with z ha hb hz
    change ((coord s).compLp ((packReal r).compLp f)) z = _
    rw [ha,hb,coord_packReal,if_neg h,hz]
    rfl
private theorem packFamily_coordinate (c : FibreIndex → HC) (r : FibreIndex) :
    (coord r).compLpL 2 Haar4 (packFamily c) = scalarReal (c r) := by
  classical
  change (coord r).compLpL 2 Haar4 (∑ s : FibreIndex, (packReal s).compLpL 2 Haar4 (c s)) = _
  rw [map_sum]
  simp only [coord_packLp]
  simp
run_cmd recordBoundary "ACTUAL_REAL_FOURIER_RECONSTRUCTION_BEGIN"
private theorem real_field_of_fourier_coefficients (c : FibreIndex → (Fin 4 → ℤ) → ℂ)
    (hc : ∀ r, Memℓp (c r) 2)
    (hs : ∀ r k, (starRingEnd ℂ) (c r (-k)) = c r k) :
    ∃ f : H12, ∀ r k, fcRead r k f = c r k := by
  let g (r : FibreIndex) : HC := inverseFourier (c r) (hc r)
  have hg (r : FibreIndex) : scalarReal (g r) = g r := by
    apply scalarReal_of_symmetry
    intro k
    rw [show scalarCoeff (-k) (g r) = c r (-k) from inverseFourier_coeff _ _ _,
      show scalarCoeff k (g r) = c r k from inverseFourier_coeff _ _ _]
    exact hs r k
  refine ⟨packFamily g,?_⟩
  intro r k
  rw [← scalarCoeff_coord,packFamily_coordinate,hg]
  exact inverseFourier_coeff _ _ _
private theorem derivative_coefficient_symmetry (u : H12) (r : FibreIndex) (j : Fin 4) (k : Fin 4 → ℤ) :
    (starRingEnd ℂ) (frequency j (-k) * fcRead r (-k) u) = frequency j k * fcRead r k u := by
  rw [map_mul,real_coefficient_symmetry]
  simp [frequency,Pi.neg_apply]
private theorem graph1_of_derivative_coefficients (u : H12)
    (hu : ∀ (r : FibreIndex) (j : Fin 4), Memℓp (fun k => frequency j k * fcRead r k u) 2) :
    ∃ v : graph1, read0 v = u := by
  classical
  have hex (j : Fin 4) : ∃ g : H12, ∀ r k, fcRead r k g = frequency j k * fcRead r k u :=
    real_field_of_fourier_coefficients (fun r k => frequency j k * fcRead r k u)
      (fun r => hu r j) (fun r k => derivative_coefficient_symmetry u r j k)
  choose g hg using hex
  let v : W1 := WithLp.toLp 2 (fun s : FirstSlots => s.elim u g)
  have hv : v ∈ graph1 := (graph1_mem v).mpr (fun r j k => hg j r k)
  exact ⟨⟨v,hv⟩,rfl⟩
end RealFourierReconstruction



section ActualCoercivity
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
private theorem coefficientMultiplier_opNorm_le (a : E4 → End12) (ha : Continuous a)
    (ε : ℝ) (hε : 0 ≤ ε) (hb : ∀ z : Torus4, ‖a (physicalRead z)‖ ≤ ε) :
    ‖coefficientMultiplier a ha‖ ≤ ε := by
  apply ContinuousLinearMap.opNorm_le_bound _ hε
  intro u
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [coefficientMultiplier_value a ha u] with z hz
  rw [hz]
  exact ((a (physicalRead z)).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hb z) (norm_nonneg _))
private theorem graph_norm_from_frozen_energy (F : graph1 →L[ℝ] H12)
    (hF : ∀ u : graph1, ∑ j : Fin 4, ‖graphDerivative j u‖ ^ 2 = ‖F u‖ ^ 2) (u : graph1) :
    ‖u‖ ≤ ‖read0 u‖ + ‖F u‖ := by
  have h : ‖u‖ ^ 2 = ‖read0 u‖ ^ 2 + ∑ j : Fin 4, ‖graphDerivative j u‖ ^ 2 := graph1_norm_sq u
  rw [hF] at h
  nlinarith [norm_nonneg u,norm_nonneg (read0 u),norm_nonneg (F u),
    mul_nonneg (norm_nonneg (read0 u)) (norm_nonneg (F u))]
private theorem derivative_norm_from_frozen_energy (F : graph1 →L[ℝ] H12)
    (hF : ∀ u : graph1, ∑ j : Fin 4, ‖graphDerivative j u‖ ^ 2 = ‖F u‖ ^ 2) (u : graph1) (j : Fin 4) :
    ‖graphDerivative j u‖ ≤ ‖F u‖ := by
  have hs : ‖graphDerivative j u‖ ^ 2 ≤ ∑ i : Fin 4, ‖graphDerivative i u‖ ^ 2 :=
    Finset.single_le_sum (fun i _ => sq_nonneg ‖graphDerivative i u‖) (Finset.mem_univ j)
  rw [hF] at hs
  nlinarith [norm_nonneg (graphDerivative j u),norm_nonneg (F u)]
private theorem periodicDifferential_difference (A : Fin 4 → E4 → End12)
    (hA : ∀ j, Continuous (A j)) (a0 : Fin 4 → End12) (B : E4 → End12) (hB : Continuous B)
    (F : graph1 →L[ℝ] H12) (hF : ∀ u : graph1,
      F u =ᵐ[Haar4] fun z => ∑ j : Fin 4, a0 j (graphDerivative j u z)) (u : graph1) :
    periodicDifferential A hA B hB u - F u =
      (∑ j : Fin 4, coefficientMultiplier (fun x => A j x-a0 j)
        ((hA j).sub continuous_const) (graphDerivative j u)) + coefficientMultiplier B hB (read0 u) := by
  have he := ae_all_iff.mpr (fun j : Fin 4 => coefficientMultiplier_value (fun x => A j x-a0 j)
    ((hA j).sub continuous_const) (graphDerivative j u))
  apply Lp.ext
  filter_upwards [periodicDifferential_value A hA B hB u,hF u,he,
    coefficientMultiplier_value B hB (read0 u),
    Lp.coeFn_sub (periodicDifferential A hA B hB u) (F u),
    Lp.coeFn_fun_finsetSum Finset.univ (fun j : Fin 4 => coefficientMultiplier (fun x => A j x-a0 j)
      ((hA j).sub continuous_const) (graphDerivative j u)),
    Lp.coeFn_add (∑ j : Fin 4, coefficientMultiplier (fun x => A j x-a0 j)
      ((hA j).sub continuous_const) (graphDerivative j u)) (coefficientMultiplier B hB (read0 u))]
    with z hp hf he hb hsub hsum hadd
  rw [hsub,hadd]
  change periodicDifferential A hA B hB u z - F u z =
    (∑ j : Fin 4, coefficientMultiplier (fun x => A j x-a0 j)
      ((hA j).sub continuous_const) (graphDerivative j u)) z + coefficientMultiplier B hB (read0 u) z
  rw [hp,hf,hsum,hb]
  have he' (j : Fin 4) : coefficientMultiplier (fun x => A j x-a0 j)
      ((hA j).sub continuous_const) (graphDerivative j u) z =
        (A j (physicalRead z)-a0 j) (graphDerivative j u z) := he j
  simp_rw [he']
  simp only [ContinuousLinearMap.sub_apply,Finset.sum_sub_distrib]
  change ((∑ j : Fin 4, A j (physicalRead z) (graphDerivative j u z)) +
    B (physicalRead z) (read0 u z)) - ∑ j : Fin 4, a0 j (graphDerivative j u z) = _
  abel
run_cmd recordBoundary "ACTUAL_PRINCIPAL_RELATIVE_ERROR_BEGIN"
private theorem periodicDifferential_relative_error (A : Fin 4 → E4 → End12)
    (hA : ∀ j, Continuous (A j)) (a0 : Fin 4 → End12)
    (hsmall : ∀ j x, ‖A j x-a0 j‖ ≤ (1 / 16 : ℝ)) (B : E4 → End12) (hB : Continuous B)
    (F : graph1 →L[ℝ] H12)
    (hFval : ∀ u : graph1, F u =ᵐ[Haar4] fun z => ∑ j : Fin 4, a0 j (graphDerivative j u z))
    (hFenergy : ∀ u : graph1, ∑ j : Fin 4, ‖graphDerivative j u‖ ^ 2 = ‖F u‖ ^ 2) (u : graph1) :
    ‖periodicDifferential A hA B hB u - F u‖ ≤
      (1 / 4 : ℝ) * ‖F u‖ + ‖coefficientMultiplier B hB‖ * ‖read0 u‖ := by
  rw [periodicDifferential_difference A hA a0 B hB F hFval u]
  apply (norm_add_le _ _).trans
  apply add_le_add _ ((coefficientMultiplier B hB).le_opNorm _)
  calc
    _ ≤ ∑ j : Fin 4, ‖coefficientMultiplier (fun x => A j x-a0 j)
        ((hA j).sub continuous_const) (graphDerivative j u)‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin 4, (1 / 16 : ℝ) * ‖F u‖ := by
      apply Finset.sum_le_sum
      intro j _
      apply ((coefficientMultiplier _ _).le_opNorm _).trans
      apply mul_le_mul
      · exact coefficientMultiplier_opNorm_le _ _ _ (by norm_num) (fun z => hsmall j _)
      · exact derivative_norm_from_frozen_energy F hFenergy u j
      · exact norm_nonneg _
      · norm_num
    _ = (1 / 4 : ℝ) * ‖F u‖ := by simp; ring
private theorem coercive_from_relative_error (P F : graph1 →L[ℝ] H12)
    (hFenergy : ∀ u : graph1, ∑ j : Fin 4, ‖graphDerivative j u‖ ^ 2 = ‖F u‖ ^ 2)
    (K : ℝ) (hK : 0 ≤ K)
    (herr : ∀ u : graph1, ‖P u-F u‖ ≤ (1 / 4 : ℝ) * ‖F u‖ + K * ‖read0 u‖) :
    ∃ c > 0, ∀ u : graph1, ‖u‖ ≤ c * (‖P u‖ + ‖read0 u‖) := by
  refine ⟨3+2*K,by positivity,?_⟩
  intro u
  have hn := graph_norm_from_frozen_energy F hFenergy u
  have ht : ‖F u‖ ≤ ‖P u‖ + ‖P u-F u‖ := by
    have h := norm_sub_le (P u) (P u-F u)
    simpa only [sub_sub_cancel] using h
  have he := herr u
  nlinarith [norm_nonneg (P u),norm_nonneg (read0 u),norm_nonneg (F u),
    mul_nonneg hK (norm_nonneg (P u)),mul_nonneg hK (norm_nonneg (read0 u))]

run_cmd recordBoundary "ACTUAL_TWO_SIDED_COERCIVITY_BEGIN"
private theorem actual_first_order_estimates (A : Fin 4 → E4 → End12)
    (hA : ∀ j, ContDiff ℝ ∞ (A j))
    (hsmall : ∀ j x, ‖A j x-principalCoefficient 1 j‖ ≤ (1 / 16 : ℝ))
    (B : E4 → End12) (hB : Continuous B) :
    let P := periodicDifferential A (fun j => (hA j).continuous) B hB
    let Q := periodicFormalAdjoint A hA B hB
    ∃ K ≥ 0,
      (∀ u : graph1, ‖P u-flatDifferential u‖ ≤ (1 / 4 : ℝ) * ‖flatDifferential u‖ + K * ‖read0 u‖) ∧
      (∀ u : graph1, ‖Q u-flatAdjointDifferential u‖ ≤ (1 / 4 : ℝ) * ‖flatAdjointDifferential u‖ + K * ‖read0 u‖) ∧
      ∃ c > 0, ∀ u : graph1, ‖u‖ ≤ c * (‖P u‖ + ‖read0 u‖) ∧ ‖u‖ ≤ c * (‖Q u‖ + ‖read0 u‖) := by
  intro P Q
  let Astar (j : Fin 4) (x : E4) : End12 := -(A j x).adjoint
  have hAst (j : Fin 4) : Continuous (Astar j) := (adjointReal.continuous.comp (hA j).continuous).neg
  let Bstar := adjointLower A B
  have hBst : Continuous Bstar := adjointLower_continuous A hA B hB
  have hsmallst (j : Fin 4) (x : E4) :
      ‖Astar j x - (-(principalCoefficient 1 j).adjoint)‖ ≤ (1 / 16 : ℝ) := by
    have he : Astar j x - (-(principalCoefficient 1 j).adjoint) =
        (principalCoefficient 1 j-A j x).adjoint := by
      change -adjointReal (A j x) - (-adjointReal (principalCoefficient 1 j)) =
        adjointReal (principalCoefficient 1 j-A j x)
      rw [map_sub]
      abel
    rw [he,ContinuousLinearMap.adjoint.norm_map,norm_sub_rev]
    exact hsmall j x
  let Kp := ‖coefficientMultiplier B hB‖
  let Kq := ‖coefficientMultiplier Bstar hBst‖
  let K := max Kp Kq
  have hK : 0 ≤ K := (norm_nonneg _).trans (le_max_left _ _)
  have hp (u : graph1) : ‖P u-flatDifferential u‖ ≤ (1 / 4 : ℝ) * ‖flatDifferential u‖ + K * ‖read0 u‖ := by
    apply (periodicDifferential_relative_error A (fun j => (hA j).continuous) _ hsmall B hB
      flatDifferential flatDifferential_value flatDifferential_energy u).trans
    have hm := mul_le_mul_of_nonneg_right (le_max_left Kp Kq) (norm_nonneg (read0 u))
    linarith only [hm]
  have hq (u : graph1) : ‖Q u-flatAdjointDifferential u‖ ≤ (1 / 4 : ℝ) * ‖flatAdjointDifferential u‖ + K * ‖read0 u‖ := by
    apply (periodicDifferential_relative_error Astar hAst _ hsmallst Bstar hBst
      flatAdjointDifferential flatAdjointDifferential_value flatAdjointDifferential_energy u).trans
    have hm := mul_le_mul_of_nonneg_right (le_max_right Kp Kq) (norm_nonneg (read0 u))
    linarith only [hm]
  obtain ⟨cp,hcp,hpcoer⟩ := coercive_from_relative_error P flatDifferential flatDifferential_energy K hK hp
  obtain ⟨cq,hcq,hqcoer⟩ := coercive_from_relative_error Q flatAdjointDifferential flatAdjointDifferential_energy K hK hq
  refine ⟨K,hK,hp,hq,max cp cq,hcp.trans_le (le_max_left _ _),?_⟩
  intro u
  exact ⟨(hpcoer u).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
    (hqcoer u).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩
end ActualCoercivity



section ProjectionDomains
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
private theorem scalar_projection_selfadjoint (R : ℕ) (PC : HC →L[ℂ] HC)
    (hc : ∀ f k, scalarCoeff k (PC f) = if k ∈ modes R then scalarCoeff k f else 0) (f g : HC) :
    inner ℂ (PC f) g = inner ℂ f (PC g) := by
  rw [← UnitAddTorus.mFourierBasis.repr.inner_map_map (PC f) g,
    ← UnitAddTorus.mFourierBasis.repr.inner_map_map f (PC g),lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro k
  simp only [UnitAddTorus.mFourierBasis_repr,← scalarCoeff_apply,hc]
  by_cases hk : k ∈ modes R <;> simp [hk]
private theorem real_projection_selfadjoint (R : ℕ) (PC : HC →L[ℂ] HC)
    (hc : ∀ f k, scalarCoeff k (PC f) = if k ∈ modes R then scalarCoeff k f else 0)
    (hr : ∀ (r : FibreIndex) (f : H12), scalarReal (PC ((coord r).compLpL 2 Haar4 f)) = PC ((coord r).compLpL 2 Haar4 f))
    (f g : H12) : inner ℝ (realProjection PC f) g = inner ℝ f (realProjection PC g) := by
  rw [real_inner_coordinates,real_inner_coordinates]
  simp_rw [realProjection_coord,hr]
  apply Finset.sum_congr rfl
  intro r _
  rw [scalar_real_inner_eq,scalar_real_inner_eq,scalar_projection_selfadjoint R PC hc]
private theorem real_projection_idempotent (R : ℕ) (PC : HC →L[ℂ] HC)
    (hc : ∀ f k, scalarCoeff k (PC f) = if k ∈ modes R then scalarCoeff k f else 0)
    (hr : ∀ (r : FibreIndex) (f : H12), scalarReal (PC ((coord r).compLpL 2 Haar4 f)) = PC ((coord r).compLpL 2 Haar4 f))
    (f : H12) : realProjection PC (realProjection PC f) = realProjection PC f := by
  apply sub_eq_zero.mp
  apply fcRead_separates
  intro r k
  rw [map_sub,realProjection_coeff R PC hc hr,realProjection_coeff R PC hc hr]
  by_cases hk : k ∈ modes R <;> simp [hk]
private theorem real_projection_contraction (R : ℕ) (PC : HC →L[ℂ] HC)
    (hc : ∀ f k, scalarCoeff k (PC f) = if k ∈ modes R then scalarCoeff k f else 0)
    (hr : ∀ (r : FibreIndex) (f : H12), scalarReal (PC ((coord r).compLpL 2 Haar4 f)) = PC ((coord r).compLpL 2 Haar4 f))
    (f : H12) : ‖realProjection PC f‖ ≤ ‖f‖ := by
  have h : ‖realProjection PC f‖ ^ 2 = inner ℝ f (realProjection PC f) := by
    rw [← real_inner_self_eq_norm_sq,real_projection_selfadjoint R PC hc hr,real_projection_idempotent R PC hc hr]
  have hb := real_inner_le_norm f (realProjection PC f)
  rw [← h] at hb
  by_cases hp : 0 < ‖realProjection PC f‖
  · exact (mul_le_mul_iff_left₀ hp).mp (by nlinarith only [hb])
  · exact (not_lt.mp hp).trans (norm_nonneg _)
run_cmd recordBoundary "FINITE_FOURIER_LIFT_ALL_L2_BEGIN"
private theorem real_projection_lifts (R : ℕ) (PC : HC →L[ℂ] HC)
    (hc : ∀ f k, scalarCoeff k (PC f) = if k ∈ modes R then scalarCoeff k f else 0)
    (hr : ∀ (r : FibreIndex) (f : H12), scalarReal (PC ((coord r).compLpL 2 Haar4 f)) = PC ((coord r).compLpL 2 Haar4 f))
    (f : H12) : ∃ u : graph1, read0 u = realProjection PC f := by
  apply graph1_of_derivative_coefficients
  intro r j
  apply memℓp_gen
  apply summable_of_ne_finset_zero (s := modes R)
  intro k hk
  rw [realProjection_coeff R PC hc hr,if_neg hk,mul_zero,norm_zero]
  simp
private theorem some_mode_bound (k : Fin 4 → ℤ) : ∃ R : ℕ, 0 < R ∧ k ∈ modes R := by
  obtain ⟨M,hM⟩ := (Set.finite_range (fun j : Fin 4 => |(k j : ℝ)|)).bddAbove
  obtain ⟨R,hR⟩ := exists_nat_gt (max M 0+1)
  refine ⟨R,?_,?_⟩
  · exact_mod_cast ((by positivity : (0 : ℝ) < max M 0+1).trans hR)
  · apply Fintype.mem_piFinset.mpr
    intro j
    have hj : |(k j : ℝ)| ≤ (R : ℝ) := (hM ⟨j,rfl⟩).trans
      ((le_max_left M 0).trans (by linarith only [hR]))
    have hl := (abs_le.mp hj).1
    have hu := (abs_le.mp hj).2
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hl,by exact_mod_cast hu⟩
run_cmd recordBoundary "ACTUAL_H1_TEST_SEPARATION_BEGIN"
private theorem read0_inner_separates (f : H12) (hf : ∀ u : graph1, inner ℝ f (read0 u) = 0) : f = 0 := by
  have hproj (R : ℕ) (hR : 0 < R) : ∃ PC : HC →L[ℂ] HC,
      (∀ g k, scalarCoeff k (PC g) = if k ∈ modes R then scalarCoeff k g else 0) ∧
      (∀ (r : FibreIndex) (g : H12), scalarReal (PC ((coord r).compLpL 2 Haar4 g)) = PC ((coord r).compLpL 2 Haar4 g)) ∧
      realProjection PC f = 0 := by
    obtain ⟨PC,hc,_,_,hr⟩ := scalar_cube_projection_real R hR
    obtain ⟨u,hu⟩ := real_projection_lifts R PC hc hr f
    have hinner : inner ℝ (realProjection PC f) (realProjection PC f) = 0 := by
      rw [real_projection_selfadjoint R PC hc hr,real_projection_idempotent R PC hc hr,← hu]
      exact hf u
    exact ⟨PC,hc,hr,((inner_self_eq_zero (𝕜 := ℝ)).mp hinner)⟩
  apply fcRead_separates
  intro r k
  obtain ⟨R,hR,hk⟩ := some_mode_bound k
  obtain ⟨PC,hc,hr,hzero⟩ := hproj R hR
  have h := realProjection_coeff R PC hc hr f r k
  rw [hzero,map_zero,if_pos hk] at h
  exact h.symm

run_cmd recordBoundary "BOUNDED_FOURIER_GRAPHS_CLOSED_DOMAIN_BEGIN"
private theorem graph1_of_bounded_fourier_lifts (u : H12) (v : ℕ → graph1) (C : ℝ)
    (hb : ∀ n j, ‖graphDerivative j (v n)‖ ≤ C)
    (hc : ∀ r k, ∀ᶠ n : ℕ in atTop, fcRead r k (read0 (v n)) = fcRead r k u) :
    ∃ x : graph1, read0 x = u := by
  apply graph1_of_derivative_coefficients
  intro r j
  let S (n : ℕ) : lp (fun _ : Fin 4 → ℤ => ℂ) 2 :=
    UnitAddTorus.mFourierBasis.repr ((coord r).compLpL 2 Haar4 (graphDerivative j (v n)))
  have hnorm (n : ℕ) : ‖S n‖ ≤ ‖(coord r).compLpL 2 Haar4‖ * C := by
    dsimp only [S]
    rw [LinearIsometryEquiv.norm_map]
    exact (((coord r).compLpL 2 Haar4).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hb n j) (norm_nonneg _))
  have hbounded : Bornology.IsBounded (Set.range S) :=
    isBounded_iff_forall_norm_le.mpr ⟨‖(coord r).compLpL 2 Haar4‖ * C,by
      rintro y ⟨n,rfl⟩
      exact hnorm n⟩
  apply lp.memℓp_of_tendsto (l := atTop) hbounded
  apply tendsto_pi_nhds.mpr
  intro k
  have he : (fun n : ℕ => S n k) =ᶠ[atTop] (fun _ => frequency j k * fcRead r k u) := by
    filter_upwards [hc r k] with n hn
    dsimp only [S]
    rw [UnitAddTorus.mFourierBasis_repr,← scalarCoeff_apply,scalarCoeff_coord]
    rw [show fcRead r k (graphDerivative j (v n)) = frequency j k * fcRead r k (read0 (v n))
      from ((graph1_mem _).mp (v n).property) r j k,hn]
  exact tendsto_const_nhds.congr' he.symm

private structure CubeData (R : ℕ) where
  PC : HC →L[ℂ] HC
  coeff : ∀ f k, scalarCoeff k (PC f) = if k ∈ modes R then scalarCoeff k f else 0
  realValue : ∀ (r : FibreIndex) (f : H12),
    scalarReal (PC ((coord r).compLpL 2 Haar4 f)) = PC ((coord r).compLpL 2 Haar4 f)
private def cubeData (R : ℕ) (hR : 0 < R) : CubeData R :=
  { PC := (scalar_cube_projection_real R hR).choose
    coeff := (scalar_cube_projection_real R hR).choose_spec.1
    realValue := (scalar_cube_projection_real R hR).choose_spec.2.2.2 }
private def cubeP (R : ℕ) (hR : 0 < R) : H12 →L[ℝ] H12 := realProjection (cubeData R hR).PC
private def cubeG (R : ℕ) (hR : 0 < R) : graph1 →L[ℝ] graph1 :=
  firstGraphProjection R (cubeData R hR).PC (cubeData R hR).coeff (cubeData R hR).realValue
private theorem cubeP_coeff (R : ℕ) (hR : 0 < R) (f : H12) (r : FibreIndex) (k : Fin 4 → ℤ) :
    fcRead r k (cubeP R hR f) = if k ∈ modes R then fcRead r k f else 0 :=
  realProjection_coeff R _ (cubeData R hR).coeff (cubeData R hR).realValue f r k
private theorem cubeP_symmetric (R : ℕ) (hR : 0 < R) (f g : H12) :
    inner ℝ (cubeP R hR f) g = inner ℝ f (cubeP R hR g) :=
  real_projection_selfadjoint R _ (cubeData R hR).coeff (cubeData R hR).realValue f g
private theorem cubeP_contraction (R : ℕ) (hR : 0 < R) (f : H12) : ‖cubeP R hR f‖ ≤ ‖f‖ :=
  real_projection_contraction R _ (cubeData R hR).coeff (cubeData R hR).realValue f
private theorem cubeP_lifts (R : ℕ) (hR : 0 < R) (f : H12) : ∃ u : graph1, read0 u = cubeP R hR f :=
  real_projection_lifts R _ (cubeData R hR).coeff (cubeData R hR).realValue f
private theorem cubeG_read (R : ℕ) (hR : 0 < R) (u : graph1) : read0 (cubeG R hR u) = cubeP R hR (read0 u) := rfl
private theorem cubeP_vector (R : ℕ) (hR : 0 < R) (f : H12) (k : Fin 4 → ℤ) :
    coefficientVector (cubeP R hR f) k = if k ∈ modes R then coefficientVector f k else 0 := by
  apply WithLp.ofLp_injective 2
  funext r
  have h := cubeP_coeff R hR f r k
  by_cases hk : k ∈ modes R
  · simpa only [if_pos hk,coefficientVector,WithLp.ofLp_toLp] using h
  · simpa only [if_neg hk,coefficientVector,WithLp.ofLp_toLp,PiLp.zero_apply] using h
private theorem flatComplexBlock_zero (ξ : Fin 4 → ℝ) : flatComplexBlock ξ 0 = 0 := by
  apply WithLp.ofLp_injective 2
  funext r
  change (Fin.cases (-1 : ℝ) (fun _ : Fin 3 => 1) r.2 : ℂ) *
    (∑ i : Fin 4, (flatSymbol ξ r.2 i : ℂ) * (0 : CC12).ofLp (r.1,i)) = 0
  simp [PiLp.zero_apply]
run_cmd recordBoundary "FOURIER_CUBE_COMMUTES_WITH_FLAT_SYSTEM_BEGIN"
private theorem weightedFlat_cube_commutes (σ : Fin 4 → ℝ) (R : ℕ) (hR : 0 < R) (u : graph1) :
    weightedFlatDifferential σ (cubeG R hR u) = cubeP R hR (weightedFlatDifferential σ u) := by
  have he (k : Fin 4 → ℤ) : coefficientVector (weightedFlatDifferential σ (cubeG R hR u)) k =
      coefficientVector (cubeP R hR (weightedFlatDifferential σ u)) k := by
    rw [weightedFlatDifferential_fourier,cubeG_read,cubeP_vector,cubeP_vector]
    by_cases hk : k ∈ modes R
    · simp only [if_pos hk]
      exact (weightedFlatDifferential_fourier σ u k).symm
    · simp only [if_neg hk,flatComplexBlock_zero,_root_.smul_zero]
  apply sub_eq_zero.mp
  apply fcRead_separates
  intro r k
  rw [map_sub]
  exact sub_eq_zero.mpr (congrArg (fun v : CC12 => v.ofLp r) (he k))
private theorem flat_cube_commutes (R : ℕ) (hR : 0 < R) (u : graph1) :
    flatDifferential (cubeG R hR u) = cubeP R hR (flatDifferential u) := by
  have he : flatDifferential = weightedFlatDifferential (fun _ => (1 : ℝ)) := by
    simp only [flatDifferential,weightedFlatDifferential,one_smul]
  rw [he]
  exact weightedFlat_cube_commutes _ R hR u
private theorem flatAdjoint_cube_commutes (R : ℕ) (hR : 0 < R) (u : graph1) :
    flatAdjointDifferential (cubeG R hR u) = cubeP R hR (flatAdjointDifferential u) :=
  weightedFlat_cube_commutes _ R hR u
private theorem modes_mono {R S : ℕ} (hRS : R ≤ S) : modes R ⊆ modes S := by
  intro k hk
  apply Fintype.mem_piFinset.mpr
  intro j
  have hj := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hk j)
  have hcast : (R : ℤ) ≤ (S : ℤ) := by exact_mod_cast hRS
  exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
private theorem eventually_mem_modes (k : Fin 4 → ℤ) : ∀ᶠ n : ℕ in atTop, k ∈ modes (n+1) := by
  obtain ⟨R,_,hk⟩ := some_mode_bound k
  filter_upwards [eventually_ge_atTop R] with n hn
  exact modes_mono (by omega) hk

private theorem constant_pairing_from_values (a : Fin 4 → End12) (F Q : graph1 →L[ℝ] H12)
    (hF : ∀ u : graph1, F u =ᵐ[Haar4] fun z => ∑ j : Fin 4, a j (graphDerivative j u z))
    (hQ : ∀ u : graph1, Q u =ᵐ[Haar4] fun z => ∑ j : Fin 4, (-(a j).adjoint) (graphDerivative j u z)) :
    ∀ u v : graph1, inner ℝ (F u) (read0 v) = inner ℝ (read0 u) (Q v) := by
  have hFeq : F = periodicDifferential (fun j (_ : E4) => a j) (fun _ => continuous_const)
      (fun _ : E4 => (0 : End12)) continuous_const := by
    apply ContinuousLinearMap.ext
    intro u
    apply Lp.ext
    filter_upwards [hF u,periodicDifferential_value (fun j (_ : E4) => a j) (fun _ => continuous_const)
      (fun _ : E4 => (0 : End12)) continuous_const u] with z hf hp
    rw [hf,hp]
    simp only [ContinuousLinearMap.zero_apply,add_zero]
    rfl
  have hQeq : Q = periodicFormalAdjoint (fun j (_ : E4) => a j) (fun _ => contDiff_const)
      (fun _ : E4 => (0 : End12)) continuous_const := by
    apply ContinuousLinearMap.ext
    intro u
    apply Lp.ext
    filter_upwards [hQ u,periodicFormalAdjoint_value (fun j (_ : E4) => a j) (fun _ => contDiff_const)
      (fun _ : E4 => (0 : End12)) continuous_const u] with z hq hp
    rw [hq,hp]
    change (∑ j : Fin 4, (-(a j).adjoint) (u.val.ofLp (some j) z)) = _
    simp [fderiv_const,Finset.sum_neg_distrib]
  rw [hFeq,hQeq]
  exact periodicDifferential_integration_by_parts _ (fun _ => contDiff_const)
    (fun _ _ _ => rfl) _ continuous_const
private theorem flat_pairing (u v : graph1) : inner ℝ (flatDifferential u) (read0 v) =
    inner ℝ (read0 u) (flatAdjointDifferential v) :=
  constant_pairing_from_values _ _ _ flatDifferential_value flatAdjointDifferential_value u v
run_cmd recordBoundary "FLAT_MAXIMAL_DOMAIN_VIA_REAL_FOURIER_PROJECTIONS_BEGIN"
private theorem maximal_domain_of_commuting_cubes (F Q : graph1 →L[ℝ] H12)
    (hEnergy : ∀ u : graph1, ∑ j : Fin 4, ‖graphDerivative j u‖ ^ 2 = ‖F u‖ ^ 2)
    (hPair : ∀ u v : graph1, inner ℝ (F u) (read0 v) = inner ℝ (read0 u) (Q v))
    (hQG : ∀ R (hR : 0 < R) v, Q (cubeG R hR v) = cubeP R hR (Q v)) (u f : H12) :
    (∀ v : graph1, inner ℝ u (Q v) = inner ℝ f (read0 v)) ↔
      ∃ x : graph1, read0 x = u ∧ F x = f := by
  constructor
  · intro hweak
    have hex (n : ℕ) := cubeP_lifts (n+1) (by omega) u
    choose v hv using hex
    have hFv (n : ℕ) : F (v n) = cubeP (n+1) (by omega) f := by
      apply sub_eq_zero.mp
      apply read0_inner_separates
      intro w
      rw [inner_sub_left]
      apply sub_eq_zero.mpr
      calc
        inner ℝ (F (v n)) (read0 w) = inner ℝ (read0 (v n)) (Q w) := hPair _ _
        _ = inner ℝ (cubeP (n+1) (by omega) u) (Q w) := by rw [hv]
        _ = inner ℝ u (cubeP (n+1) (by omega) (Q w)) := cubeP_symmetric _ _ _ _
        _ = inner ℝ u (Q (cubeG (n+1) (by omega) w)) := by rw [hQG]
        _ = inner ℝ f (read0 (cubeG (n+1) (by omega) w)) := hweak _
        _ = inner ℝ f (cubeP (n+1) (by omega) (read0 w)) := by rw [cubeG_read]
        _ = inner ℝ (cubeP (n+1) (by omega) f) (read0 w) := (cubeP_symmetric _ _ _ _).symm
    have hb (n : ℕ) (j : Fin 4) : ‖graphDerivative j (v n)‖ ≤ ‖f‖ := by
      apply (derivative_norm_from_frozen_energy F hEnergy (v n) j).trans
      rw [hFv]
      exact cubeP_contraction _ _ _
    have hc (r : FibreIndex) (k : Fin 4 → ℤ) : ∀ᶠ n : ℕ in atTop,
        fcRead r k (read0 (v n)) = fcRead r k u := by
      filter_upwards [eventually_mem_modes k] with n hn
      rw [hv,cubeP_coeff,if_pos hn]
    obtain ⟨x,hx⟩ := graph1_of_bounded_fourier_lifts u v ‖f‖ hb hc
    refine ⟨x,hx,?_⟩
    apply sub_eq_zero.mp
    apply read0_inner_separates
    intro w
    rw [inner_sub_left,hPair,hx,hweak,sub_self]
  · rintro ⟨x,rfl,rfl⟩ v
    exact (hPair x v).symm
private theorem flat_maximal_domains (u f : H12) :
    ((∀ v : graph1, inner ℝ u (flatAdjointDifferential v) = inner ℝ f (read0 v)) ↔
      ∃ x : graph1, read0 x = u ∧ flatDifferential x = f) ∧
    ((∀ v : graph1, inner ℝ u (flatDifferential v) = inner ℝ f (read0 v)) ↔
      ∃ x : graph1, read0 x = u ∧ flatAdjointDifferential x = f) := by
  constructor
  · exact maximal_domain_of_commuting_cubes _ _ flatDifferential_energy flat_pairing flatAdjoint_cube_commutes u f
  · apply maximal_domain_of_commuting_cubes _ _ flatAdjointDifferential_energy _ flat_cube_commutes u f
    intro x y
    exact (real_inner_comm _ _).trans ((flat_pairing y x).symm.trans (real_inner_comm _ _))
end ProjectionDomains



section AbstractRiesz
variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
private def graphGram (P J : V →L[ℝ] H) : V →L[ℝ] V :=
  P.adjoint.comp P + J.adjoint.comp J
private theorem graphGram_inner (P J : V →L[ℝ] H) (u v : V) :
    inner ℝ (graphGram P J u) v = inner ℝ (P u) (P v) + inner ℝ (J u) (J v) := by
  change inner ℝ (P.adjoint (P u) + J.adjoint (J u)) v = _
  rw [inner_add_left,adjoint_inner_left,adjoint_inner_left]

private theorem graphGram_equiv (P J : V →L[ℝ] H)
    (c : ℝ) (hc : 0 < c) (hb : ∀ v : V, ‖v‖ ≤ c * (‖P v‖ + ‖J v‖)) :
    ∃ e : V ≃L[ℝ] V, (e : V →L[ℝ] V) = graphGram P J := by
  let t : ℝ := (2 * c ^ 2)⁻¹
  have ht : 0 < t := inv_pos.mpr (mul_pos (by norm_num) (sq_pos_of_pos hc))
  have hcoer (v : V) : t * ‖v‖ * ‖v‖ ≤ inner ℝ (graphGram P J v) v := by
    rw [graphGram_inner,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
    have h := sq_le_sq₀ (norm_nonneg v) (mul_nonneg hc.le (add_nonneg (norm_nonneg _) (norm_nonneg _))) |>.mpr (hb v)
    dsimp only [t]
    have hd : 0 < 2 * c ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos hc)
    apply (mul_le_mul_iff_right₀ hd).mp
    have hi : (2 * c ^ 2) * ((2 * c ^ 2)⁻¹ * ‖v‖ * ‖v‖) = ‖v‖ ^ 2 := by
      field_simp
    rw [hi]
    nlinarith [sq_nonneg (‖P v‖ - ‖J v‖),sq_nonneg c]
  have hbound (v : V) : t * ‖v‖ ≤ ‖graphGram P J v‖ := by
    by_cases hv : 0 < ‖v‖
    · exact (mul_le_mul_iff_left₀ hv).mp ((hcoer v).trans (real_inner_le_norm _ _))
    · have hz : v = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp hv) (norm_nonneg _))
      simp [hz]
  have hanti : AntilipschitzWith t⁻¹.toNNReal (graphGram P J) := by
    apply ContinuousLinearMap.antilipschitz_of_bound
    intro v
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr ht.le)]
    exact (le_inv_mul_iff₀ ht).mpr (hbound v)
  have hclosed : IsClosed ((graphGram P J).range : Set V) :=
    hanti.isClosed_range (graphGram P J).uniformContinuous
  have hrange : (graphGram P J).range = ⊤ := by
    letI := hclosed.completeSpace_coe
    rw [← (graphGram P J).range.orthogonal_orthogonal]
    rw [Submodule.eq_top_iff']
    intro v w hw
    have hz : w = 0 := by
      have he : inner ℝ (graphGram P J w) w = 0 := hw _ ⟨w,rfl⟩
      have hh := hcoer w
      rw [he] at hh
      have hn : ‖w‖ = 0 := by
        have hh' : ‖w‖ * ‖w‖ ≤ 0 := (mul_le_mul_iff_right₀ ht).mp (by nlinarith only [hh])
        nlinarith [norm_nonneg w]
      exact norm_eq_zero.mp hn
    subst w
    exact inner_zero_left _
  have hker : (graphGram P J).ker = ⊥ := LinearMap.ker_eq_bot.mpr hanti.injective
  exact ⟨ContinuousLinearEquiv.ofBijective (graphGram P J) hker hrange,rfl⟩

private theorem first_riesz_forms (P J : V →L[ℝ] H)
    (c : ℝ) (hc : 0 < c) (hb : ∀ v : V, ‖v‖ ≤ c * (‖P v‖ + ‖J v‖)) :
    ∃ (G R : H →L[ℝ] V),
      (∀ f v, inner ℝ (P (G f)) (P v) + inner ℝ (J (G f)) (J v) = inner ℝ f (J v)) ∧
      (∀ y v, inner ℝ (P (R y)) (P v) + inner ℝ (J (R y)) (J v) = inner ℝ y (P v)) ∧
      ContinuousLinearMap.id ℝ V - R.comp P = G.comp J := by
  obtain ⟨e,he⟩ := graphGram_equiv P J c hc hb
  let G : H →L[ℝ] V := e.symm.toContinuousLinearMap.comp J.adjoint
  let R : H →L[ℝ] V := e.symm.toContinuousLinearMap.comp P.adjoint
  have hG (f : H) : graphGram P J (G f) = J.adjoint f := by
    change (graphGram P J) (e.symm (J.adjoint f)) = _
    rw [← he]
    exact e.apply_symm_apply _
  have hR (f : H) : graphGram P J (R f) = P.adjoint f := by
    change (graphGram P J) (e.symm (P.adjoint f)) = _
    rw [← he]
    exact e.apply_symm_apply _
  refine ⟨G,R,?_,?_,?_⟩
  · intro f v
    rw [← graphGram_inner,hG,adjoint_inner_left]
  · intro y v
    rw [← graphGram_inner,hR,adjoint_inner_left]
  · ext v
    apply e.injective
    change (e : V →L[ℝ] V) (v - R (P v)) = (e : V →L[ℝ] V) (G (J v))
    rw [he,map_sub,hR,hG]
    change P.adjoint (P v) + J.adjoint (J v) - P.adjoint (P v) = J.adjoint (J v)
    abel

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
private theorem bounded_unique_lift (L : W →L[ℝ] V) (hL : Function.Injective L)
    (T : H →L[ℝ] V) (C : ℝ)
    (hlift : ∀ f : H, ∃ w : W, L w = T f ∧ ‖w‖ ≤ C * ‖f‖) :
    ∃ S : H →L[ℝ] W, L.comp S = T ∧ ∀ f, ‖S f‖ ≤ C * ‖f‖ := by
  classical
  let s (f : H) : W := (hlift f).choose
  have hs (f : H) : L (s f) = T f ∧ ‖s f‖ ≤ C * ‖f‖ := (hlift f).choose_spec
  let l : H →ₗ[ℝ] W :=
    { toFun := s
      map_add' := by
        intro f g
        apply hL
        rw [map_add,(hs _).1,(hs _).1,(hs _).1,map_add]
      map_smul' := by
        intro a f
        apply hL
        rw [map_smul,(hs _).1,(hs _).1,map_smul]
        rfl
    }
  refine ⟨l.mkContinuous C (fun f => (hs f).2),?_,?_⟩
  · ext f
    exact (hs f).1
  · intro f
    exact (hs f).2

private theorem regularized_riesz_lift (P Q J : V →L[ℝ] H)
    (hJ : Function.Injective J) (L : W →L[ℝ] V) (hL : Function.Injective L)
    (G : H →L[ℝ] V)
    (hG : ∀ f v, inner ℝ (P (G f)) (P v) + inner ℝ (J (G f)) (J v) = inner ℝ f (J v))
    (c : ℝ) (hc : 0 < c) (hcoer : ∀ v : V, ‖v‖ ≤ c * (‖Q v‖ + ‖J v‖))
    (hmax : ∀ u f : H, (∀ v : V, inner ℝ u (P v) = inner ℝ f (J v)) ↔
      ∃ x : V, J x = u ∧ Q x = f)
    (d : ℝ) (hreg : ∀ u v : V, P u = J v →
      ∃ z : W, L z = u ∧ ‖z‖ ≤ d * (‖u‖ + ‖v‖)) (hd : 0 ≤ d) :
    ∃ (G2 : H →L[ℝ] W) (D : H →L[ℝ] V),
      L.comp G2 = G ∧ J.comp D = P.comp G ∧ Q.comp D = ContinuousLinearMap.id ℝ H - J.comp G := by
  have hex (f : H) : ∃ v : V, J v = P (G f) ∧ Q v = f - J (G f) := by
    apply (hmax (P (G f)) (f - J (G f))).mp
    intro v
    rw [inner_sub_left]
    linarith only [hG f v]
  let Dbound : ℝ := c * (1 + ‖J‖ * ‖G‖ + ‖P‖ * ‖G‖)
  have hDnorm (f : H) (v : V) (hv : J v = P (G f) ∧ Q v = f - J (G f)) :
      ‖v‖ ≤ Dbound * ‖f‖ := by
    calc
      ‖v‖ ≤ c * (‖Q v‖ + ‖J v‖) := hcoer v
      _ = c * (‖f - J (G f)‖ + ‖P (G f)‖) := by rw [hv.1,hv.2]
      _ ≤ c * (‖f‖ + ‖J (G f)‖ + ‖P (G f)‖) := by
        gcongr
        exact norm_sub_le _ _
      _ ≤ c * (‖f‖ + ‖J‖ * (‖G‖ * ‖f‖) + ‖P‖ * (‖G‖ * ‖f‖)) := by
        apply mul_le_mul_of_nonneg_left _ hc.le
        apply add_le_add
        · apply add_le_add_right
          exact (J.le_opNorm _).trans (mul_le_mul_of_nonneg_left (G.le_opNorm f) (norm_nonneg J))
        · exact (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left (G.le_opNorm f) (norm_nonneg P))
      _ = Dbound * ‖f‖ := by dsimp only [Dbound]; ring
  obtain ⟨D,hD,hDb⟩ := bounded_unique_lift J hJ (P.comp G) Dbound (by
    intro f
    obtain ⟨v,hv⟩ := hex f
    exact ⟨v,hv.1,hDnorm f v hv⟩)
  have hDval (f : H) : J (D f) = P (G f) ∧ Q (D f) = f - J (G f) := by
    obtain ⟨v,hv⟩ := hex f
    have he : D f = v := hJ ((congrArg (fun T : H →L[ℝ] H => T f) hD).trans hv.1.symm)
    simpa only [he] using hv
  let bound : ℝ := d * (‖G‖ + Dbound)
  obtain ⟨G2,hG2,_⟩ := bounded_unique_lift L hL G bound (by
    intro f
    obtain ⟨z,hz,hzb⟩ := hreg (G f) (D f) (hDval f).1.symm
    refine ⟨z,hz,hzb.trans ?_⟩
    calc
      d * (‖G f‖ + ‖D f‖) ≤ d * (‖G‖ * ‖f‖ + Dbound * ‖f‖) := by
        gcongr
        · exact G.le_opNorm _
        · exact hDb f
      _ = bound * ‖f‖ := by dsimp only [bound]; ring)
  refine ⟨G2,D,hG2,hD,?_⟩
  ext f
  exact (hDval f).2

private theorem abstract_two_riesz_parametrices (P Q J : V →L[ℝ] H)
    (hJ : Function.Injective J) (L : W →L[ℝ] V) (hL : Function.Injective L)
    (c : ℝ) (hc : 0 < c)
    (hcoerP : ∀ v : V, ‖v‖ ≤ c * (‖P v‖ + ‖J v‖))
    (hcoerQ : ∀ v : V, ‖v‖ ≤ c * (‖Q v‖ + ‖J v‖))
    (hmaxP : ∀ u f : H, (∀ v : V, inner ℝ u (Q v) = inner ℝ f (J v)) ↔
      ∃ x : V, J x = u ∧ P x = f)
    (hmaxQ : ∀ u f : H, (∀ v : V, inner ℝ u (P v) = inner ℝ f (J v)) ↔
      ∃ x : V, J x = u ∧ Q x = f)
    (d : ℝ) (hd : 0 ≤ d)
    (hregP : ∀ u v : V, P u = J v → ∃ z : W, L z = u ∧ ‖z‖ ≤ d * (‖u‖ + ‖v‖))
    (hregQ : ∀ u v : V, Q u = J v → ∃ z : W, L z = u ∧ ‖z‖ ≤ d * (‖u‖ + ‖v‖))
    (hcompactJ : IsCompactOperator (J : V → H)) (hcompactL : IsCompactOperator (L : W → V)) :
    ∃ (GS GT : H →L[ℝ] W) (RL RR : H →L[ℝ] V),
      (∀ f v, inner ℝ (P (L (GS f))) (P v) + inner ℝ (J (L (GS f))) (J v) = inner ℝ f (J v)) ∧
      (∀ f v, inner ℝ (Q (L (GT f))) (Q v) + inner ℝ (J (L (GT f))) (J v) = inner ℝ f (J v)) ∧
      (∀ y v, inner ℝ (P (RL y)) (P v) + inner ℝ (J (RL y)) (J v) = inner ℝ y (P v)) ∧
      (∀ y, J (RR y) = Q (L (GT y))) ∧
      let EX := ContinuousLinearMap.id ℝ V - RL.comp P
      let EY := ContinuousLinearMap.id ℝ H - P.comp RR
      EX = L.comp (GS.comp J) ∧ EY = J.comp (L.comp GT) ∧
        IsCompactOperator (EX : V → V) ∧ IsCompactOperator (EY : H → H) := by
  obtain ⟨GS0,RL,hGS0,hRL,hEX0⟩ := first_riesz_forms P J c hc hcoerP
  obtain ⟨GT0,_,hGT0,_,_⟩ := first_riesz_forms Q J c hc hcoerQ
  obtain ⟨GS,DS,hGS,_,_⟩ :=
    regularized_riesz_lift P Q J hJ L hL GS0 hGS0 c hc hcoerQ hmaxQ d hregP hd
  obtain ⟨GT,RR,hGT,hRR,hPRR⟩ :=
    regularized_riesz_lift Q P J hJ L hL GT0 hGT0 c hc hcoerP hmaxP d hregQ hd
  have hGSval (f : H) : L (GS f) = GS0 f := congrArg (fun T : H →L[ℝ] V => T f) hGS
  have hGTval (f : H) : L (GT f) = GT0 f := congrArg (fun T : H →L[ℝ] V => T f) hGT
  have hEX : ContinuousLinearMap.id ℝ V - RL.comp P = L.comp (GS.comp J) := by
    rw [hEX0]
    ext v
    exact (hGSval (J v)).symm
  have hEY : ContinuousLinearMap.id ℝ H - P.comp RR = J.comp (L.comp GT) := by
    ext f
    change f - P (RR f) = J (L (GT f))
    rw [hGTval]
    have h := congrArg (fun T : H →L[ℝ] H => T f) hPRR
    change P (RR f) = f - J (GT0 f) at h
    rw [h]
    abel
  refine ⟨GS,GT,RL,RR,?_,?_,hRL,?_,hEX,hEY,?_,?_⟩
  · intro f v
    rw [hGSval]
    exact hGS0 f v
  · intro f v
    rw [hGTval]
    exact hGT0 f v
  · intro y
    rw [hGTval]
    exact congrArg (fun T : H →L[ℝ] H => T y) hRR
  · rw [hEX]
    exact hcompactL.comp_clm (GS.comp J)
  · rw [hEY]
    exact hcompactJ.comp_clm (L.comp GT)
end AbstractRiesz



section BlockResolvents
variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
private def diracBlock (P Q J : V →L[ℝ] H) (a : ℝ) : (V × V) →L[ℝ] (H × H) :=
  ((a • J).comp (ContinuousLinearMap.fst ℝ V V) + Q.comp (ContinuousLinearMap.snd ℝ V V)).prod
    ((-P).comp (ContinuousLinearMap.fst ℝ V V) + (a • J).comp (ContinuousLinearMap.snd ℝ V V))
private theorem diracBlock_apply (P Q J : V →L[ℝ] H) (a : ℝ) (x : V × V) :
    diracBlock P Q J a x = (a • J x.1 + Q x.2,-P x.1 + a • J x.2) := rfl
private theorem diracBlock_energy (P Q J : V →L[ℝ] H) (a : ℝ)
    (hpair : ∀ x y : V, inner ℝ (P x) (J y) = inner ℝ (J x) (Q y)) (x y : V) :
    ‖a • J x + Q y‖ ^ 2 + ‖-P x + a • J y‖ ^ 2 =
      a ^ 2 * (‖J x‖ ^ 2 + ‖J y‖ ^ 2) + ‖P x‖ ^ 2 + ‖Q y‖ ^ 2 := by
  rw [norm_add_sq_real,norm_add_sq_real,norm_smul,norm_smul,norm_neg,
    real_inner_smul_left,real_inner_smul_right,inner_neg_left,hpair]
  simp only [mul_pow,Real.norm_eq_abs,sq_abs]
  ring
private theorem diracBlock_surjective (P Q J : V →L[ℝ] H) (a : ℝ) (ha : 0 < a)
    (c : ℝ) (hc : 0 < c) (hb : ∀ v : V, ‖v‖ ≤ c * (‖P v‖ + ‖J v‖))
    (hmax : ∀ u f : H, (∀ v : V, inner ℝ u (P v) = inner ℝ f (J v)) ↔
      ∃ x : V, J x = u ∧ Q x = f) : Function.Surjective (diracBlock P Q J a) := by
  have hcoer (v : V) : ‖v‖ ≤ (c * max 1 a⁻¹) * (‖P v‖ + ‖(a • J) v‖) := by
    apply (hb v).trans
    have h1 : 1 ≤ max 1 a⁻¹ := le_max_left _ _
    have h2 : 1 ≤ max 1 a⁻¹ * a := by
      have h := mul_le_mul_of_nonneg_right (le_max_right 1 a⁻¹) ha.le
      simpa only [inv_mul_cancel₀ ha.ne'] using h
    change c * (‖P v‖ + ‖J v‖) ≤ c * max 1 a⁻¹ * (‖P v‖ + ‖a • J v‖)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha]
    nlinarith [mul_le_mul_of_nonneg_right h1 (norm_nonneg (P v)),
      mul_le_mul_of_nonneg_right h2 (norm_nonneg (J v))]
  obtain ⟨e,he⟩ := graphGram_equiv P (a • J) (c * max 1 a⁻¹)
    (mul_pos hc (lt_of_lt_of_le zero_lt_one (le_max_left _ _))) hcoer
  rintro ⟨f,g⟩
  let x := e.symm (a • J.adjoint f - P.adjoint g)
  have hx (v : V) : inner ℝ (P x) (P v) + a ^ 2 * inner ℝ (J x) (J v) =
      a * inner ℝ f (J v) - inner ℝ g (P v) := by
    have h : graphGram P (a • J) x = a • J.adjoint f - P.adjoint g := by
      rw [← he]
      exact e.apply_symm_apply _
    have hh := congrArg (fun z : V => inner ℝ z v) h
    rw [graphGram_inner,inner_sub_left,real_inner_smul_left,adjoint_inner_left,adjoint_inner_left] at hh
    simpa only [ContinuousLinearMap.smul_apply,real_inner_smul_left,real_inner_smul_right,pow_two,mul_assoc] using hh
  obtain ⟨y,hy,hQy⟩ := (hmax (a⁻¹ • (g + P x)) (f - a • J x)).mp (by
    intro v
    rw [real_inner_smul_left,inner_add_left,inner_sub_left,real_inner_smul_left]
    have hh := hx v
    apply (mul_left_cancel₀ ha.ne')
    rw [mul_sub,← mul_assoc, mul_inv_cancel₀ ha.ne',one_mul]
    nlinarith only [hh])
  refine ⟨(x,y),?_⟩
  apply Prod.ext
  · change a • J x + Q y = f
    rw [hQy]
    abel
  · change -P x + a • J y = g
    rw [hy,smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
    abel
private theorem diracBlock_bounds (P Q J : V →L[ℝ] H) (a : ℝ) (ha : 0 < a)
    (hpair : ∀ x y : V, inner ℝ (P x) (J y) = inner ℝ (J x) (Q y)) (x : V × V) :
    ‖P x.1‖ ≤ 2 * ‖diracBlock P Q J a x‖ ∧
    ‖Q x.2‖ ≤ 2 * ‖diracBlock P Q J a x‖ ∧
    ‖J x.1‖ ≤ (2 / a) * ‖diracBlock P Q J a x‖ ∧
    ‖J x.2‖ ≤ (2 / a) * ‖diracBlock P Q J a x‖ := by
  let n := ‖diracBlock P Q J a x‖
  have hf : ‖a • J x.1 + Q x.2‖ ≤ n := norm_fst_le (diracBlock P Q J a x)
  have hg : ‖-P x.1 + a • J x.2‖ ≤ n := norm_snd_le (diracBlock P Q J a x)
  have hn : 0 ≤ n := norm_nonneg _
  have he := diracBlock_energy P Q J a hpair x.1 x.2
  have hh : a ^ 2 * (‖J x.1‖ ^ 2 + ‖J x.2‖ ^ 2) + ‖P x.1‖ ^ 2 + ‖Q x.2‖ ^ 2 ≤ 2*n^2 := by
    nlinarith [sq_le_sq₀ (norm_nonneg _) hn |>.mpr hf,sq_le_sq₀ (norm_nonneg _) hn |>.mpr hg]
  have hp : ‖P x.1‖ ≤ 2*n := by nlinarith [sq_nonneg ‖Q x.2‖,sq_nonneg ‖J x.1‖,sq_nonneg ‖J x.2‖]
  have hq : ‖Q x.2‖ ≤ 2*n := by nlinarith [sq_nonneg ‖P x.1‖,sq_nonneg ‖J x.1‖,sq_nonneg ‖J x.2‖]
  have hj1 : a * ‖J x.1‖ ≤ 2*n := by nlinarith [sq_nonneg ‖P x.1‖,sq_nonneg ‖Q x.2‖,sq_nonneg ‖J x.2‖]
  have hj2 : a * ‖J x.2‖ ≤ 2*n := by nlinarith [sq_nonneg ‖P x.1‖,sq_nonneg ‖Q x.2‖,sq_nonneg ‖J x.1‖]
  refine ⟨hp,hq,?_,?_⟩
  · calc
      ‖J x.1‖ ≤ (2*n)/a := (le_div_iff₀ ha).mpr (by nlinarith only [hj1])
      _ = (2/a)*n := by ring
  · calc
      ‖J x.2‖ ≤ (2*n)/a := (le_div_iff₀ ha).mpr (by nlinarith only [hj2])
      _ = (2/a)*n := by ring

private theorem diracBlock_injective (P Q J : V →L[ℝ] H) (a : ℝ) (ha : 0 < a)
    (hJ : Function.Injective J)
    (hpair : ∀ x y : V, inner ℝ (P x) (J y) = inner ℝ (J x) (Q y)) :
    Function.Injective (diracBlock P Q J a) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨x,y⟩ hz
  have hh := diracBlock_bounds P Q J a ha hpair (x,y)
  rw [hz,norm_zero,mul_zero,mul_zero] at hh
  have hx : x = 0 := hJ (by simpa only [map_zero] using norm_eq_zero.mp (le_antisymm hh.2.2.1 (norm_nonneg _)))
  have hy : y = 0 := hJ (by simpa only [map_zero] using norm_eq_zero.mp (le_antisymm hh.2.2.2 (norm_nonneg _)))
  exact Prod.ext hx hy
private theorem maximal_domain_of_block_surjective (P Q J : V →L[ℝ] H)
    (hJ : Function.Injective J)
    (hpair : ∀ x y : V, inner ℝ (P x) (J y) = inner ℝ (J x) (Q y))
    (a : ℝ) (ha : 0 < a) (hsur : Function.Surjective (diracBlock P Q J a)) (u f : H) :
    (∀ v : V, inner ℝ u (Q v) = inner ℝ f (J v)) ↔ ∃ x : V, J x = u ∧ P x = f := by
  constructor
  · intro hw
    obtain ⟨⟨x,y⟩,he⟩ := hsur (a • u,-f)
    have he1 : a • J x + Q y = a • u := congrArg Prod.fst he
    have he2 : -P x + a • J y = -f := congrArg Prod.snd he
    have hqy : Q y = a • (u-J x) := by
      rw [smul_sub]
      apply (eq_sub_iff_add_eq).mpr
      simpa only [add_comm] using he1
    have hpf : f - P x = -(a • J y) := by
      apply eq_neg_iff_add_eq_zero.mpr
      calc
        (f-P x)+(a • J y) = f+(-P x+a • J y) := by abel
        _ = f+(-f) := by rw [he2]
        _ = 0 := add_neg_cancel f
    have hh : inner ℝ (u-J x) (Q y) = inner ℝ (f-P x) (J y) := by
      rw [inner_sub_left,inner_sub_left,hw,hpair]
    rw [hqy,hpf,real_inner_smul_right,inner_neg_left,real_inner_smul_left,
      real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at hh
    have hh0 : ‖u-J x‖^2 + ‖J y‖^2 = 0 := by
      apply (mul_left_cancel₀ ha.ne')
      nlinarith only [hh]
    have hz : u-J x = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖J y‖,norm_nonneg (u-J x)])
    have hy : y = 0 := hJ (by
      rw [map_zero]
      exact norm_eq_zero.mp (by nlinarith [sq_nonneg ‖u-J x‖,norm_nonneg (J y)]))
    refine ⟨x,(sub_eq_zero.mp hz).symm,?_⟩
    rw [hy,map_zero,smul_zero,neg_zero] at hpf
    exact (sub_eq_zero.mp hpf).symm
  · rintro ⟨x,rfl,rfl⟩ v
    exact (hpair x v).symm
private theorem diracBlock_surjective_swap (P Q J : V →L[ℝ] H) (a : ℝ)
    (hsur : Function.Surjective (diracBlock P Q J a)) : Function.Surjective (diracBlock Q P J a) := by
  rintro ⟨f,g⟩
  obtain ⟨⟨x,y⟩,he⟩ := hsur (-g,f)
  refine ⟨(y,-x),?_⟩
  have he1 : a • J x + Q y = -g := congrArg Prod.fst he
  have he2 : -P x + a • J y = f := congrArg Prod.snd he
  apply Prod.ext
  · change a • J y + P (-x) = f
    rw [map_neg]
    simpa only [add_comm] using he2
  · change -Q y + a • J (-x) = g
    rw [map_neg,smul_neg]
    have hh := congrArg (fun z : H => -z) he1
    simpa only [neg_add,neg_neg,add_comm] using hh

run_cmd recordBoundary "VARIABLE_MAXIMAL_DOMAINS_NEUMANN_BEGIN"
private theorem diracBlock_perturbed_surjective (P Q F G J : V →L[ℝ] H)
    (hJ : Function.Injective J)
    (hpair : ∀ x y : V, inner ℝ (F x) (J y) = inner ℝ (J x) (G y))
    (c : ℝ) (hc : 0 < c) (hb : ∀ v : V, ‖v‖ ≤ c * (‖F v‖ + ‖J v‖))
    (hmax : ∀ u f : H, (∀ v : V, inner ℝ u (F v) = inner ℝ f (J v)) ↔
      ∃ x : V, J x = u ∧ G x = f)
    (K : ℝ) (hK : 0 ≤ K)
    (hp : ∀ v : V, ‖P v-F v‖ ≤ (1/4:ℝ)*‖F v‖+K*‖J v‖)
    (hq : ∀ v : V, ‖Q v-G v‖ ≤ (1/4:ℝ)*‖G v‖+K*‖J v‖) :
    ∃ a > 0, Function.Surjective (diracBlock P Q J a) := by
  let a := 8*K+1
  have ha : 0 < a := by dsimp only [a]; linarith
  let L0 := diracBlock F G J a
  have hLi : Function.Injective L0 := diracBlock_injective F G J a ha hJ hpair
  have hLs : Function.Surjective L0 := diracBlock_surjective F G J a ha c hc hb hmax
  let e : (V × V) ≃L[ℝ] (H × H) := ContinuousLinearEquiv.ofBijective L0
    (LinearMap.ker_eq_bot.mpr hLi) (LinearMap.range_eq_top.mpr hLs)
  let S : (H × H) →L[ℝ] (V × V) := e.symm.toContinuousLinearMap
  let T : (H × H) →L[ℝ] (H × H) := (diracBlock P Q J a-L0).comp S
  have hLS (z : H × H) : L0 (S z) = z := e.apply_symm_apply z
  have hT (z : H × H) : T z = (Q (S z).2-G (S z).2,-(P (S z).1-F (S z).1)) := by
    change (a • J (S z).1 + Q (S z).2,-P (S z).1 + a • J (S z).2) -
      (a • J (S z).1 + G (S z).2,-F (S z).1 + a • J (S z).2) = _
    apply Prod.ext <;> dsimp only [Prod.fst_sub,Prod.snd_sub] <;> abel
  have hcoef : (1/2:ℝ)+K*(2/a) ≤ 3/4 := by
    have hdiv : K*(2/a) ≤ 1/4 := by
      calc
        K*(2/a) = (2*K)/a := by ring
        _ ≤ 1/4 := (div_le_iff₀ ha).mpr (by dsimp only [a]; linarith)
    linarith only [hdiv]
  have hnorm : ‖T‖ ≤ (3/4:ℝ) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro z
    have hbds := diracBlock_bounds F G J a ha hpair (S z)
    rw [hLS] at hbds
    rw [hT]
    apply norm_prod_le_iff.mpr
    constructor
    · apply (hq _).trans
      calc
        (1/4:ℝ)*‖G (S z).2‖+K*‖J (S z).2‖ ≤ ((1/2:ℝ)+K*(2/a))*‖z‖ := by
          nlinarith only [mul_le_mul_of_nonneg_left hbds.2.1 (by norm_num : (0:ℝ)≤1/4),
            mul_le_mul_of_nonneg_left hbds.2.2.2 hK]
        _ ≤ (3/4:ℝ)*‖z‖ := mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
    · rw [norm_neg]
      apply (hp _).trans
      calc
        (1/4:ℝ)*‖F (S z).1‖+K*‖J (S z).1‖ ≤ ((1/2:ℝ)+K*(2/a))*‖z‖ := by
          nlinarith only [mul_le_mul_of_nonneg_left hbds.1 (by norm_num : (0:ℝ)≤1/4),
            mul_le_mul_of_nonneg_left hbds.2.2.1 hK]
        _ ≤ (3/4:ℝ)*‖z‖ := mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
  have hunit : IsUnit (1+T) := by
    have hneg : ‖(-T : (H × H) →L[ℝ] (H × H))‖ < 1 := by
      rw [ContinuousLinearMap.opNorm_neg]
      linarith only [hnorm]
    have h := isUnit_one_sub_of_norm_lt_one (R := (H × H) →L[ℝ] (H × H)) hneg
    simpa only [sub_neg_eq_add] using h
  obtain ⟨B,hB⟩ := hunit.exists_right_inv
  refine ⟨a,ha,?_⟩
  intro f
  refine ⟨S (B f),?_⟩
  have heq := congrArg (fun Z : (H × H) →L[ℝ] (H × H) => Z f) hB
  change B f + T (B f) = f at heq
  have hh := hLS (B f)
  change B f + (diracBlock P Q J a (S (B f))-L0 (S (B f))) = f at heq
  rw [hh] at heq
  simpa only [add_sub_cancel] using heq
end BlockResolvents

section ActualMaximalDomains
private theorem actual_maximal_domains (A : Fin 4 → E4 → End12) (hA : ∀ j, ContDiff ℝ ∞ (A j))
    (hAp : ∀ j n x, A j (x+lattice n) = A j x)
    (hsmall : ∀ j x, ‖A j x-principalCoefficient 1 j‖ ≤ (1/16:ℝ))
    (B : E4 → End12) (hB : Continuous B) :
    let P := periodicDifferential A (fun j => (hA j).continuous) B hB
    let Q := periodicFormalAdjoint A hA B hB
    ∀ u f : H12,
      ((∀ v : graph1, inner ℝ u (Q v) = inner ℝ f (read0 v)) ↔ ∃ x : graph1, read0 x = u ∧ P x = f) ∧
      ((∀ v : graph1, inner ℝ u (P v) = inner ℝ f (read0 v)) ↔ ∃ x : graph1, read0 x = u ∧ Q x = f) := by
  intro P Q
  have hpair : ∀ x y : graph1, inner ℝ (P x) (read0 y) = inner ℝ (read0 x) (Q y) :=
    periodicDifferential_integration_by_parts A hA hAp B hB
  obtain ⟨K,hK,hp,hq,c,hc,hcoer⟩ := actual_first_order_estimates A hA hsmall B hB
  have hflat : ∀ u : graph1, ‖u‖ ≤ 2*(‖flatDifferential u‖+‖read0 u‖) := by
    intro u
    exact (graph_norm_from_frozen_energy flatDifferential flatDifferential_energy u).trans (by
      nlinarith [norm_nonneg (flatDifferential u),norm_nonneg (read0 u)])
  obtain ⟨a,ha,hsur⟩ := diracBlock_perturbed_surjective P Q flatDifferential flatAdjointDifferential read0
    read0_injective flat_pairing 2 (by norm_num) hflat (fun u f => (flat_maximal_domains u f).2) K hK hp hq
  intro u f
  constructor
  · exact maximal_domain_of_block_surjective P Q read0 read0_injective hpair a ha hsur u f
  · apply maximal_domain_of_block_surjective Q P read0 read0_injective _ a ha
      (diracBlock_surjective_swap P Q read0 a hsur) u f
    intro x y
    exact (real_inner_comm _ _).trans ((hpair y x).symm.trans (real_inner_comm _ _))
end ActualMaximalDomains




section SecondGraphRegularity
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
private theorem cubeG_slot (R : ℕ) (hR : 0 < R) (u : graph1) (s : FirstSlots) :
    (cubeG R hR u).val.ofLp s = cubeP R hR (u.val.ofLp s) := rfl
private theorem cubeG_symmetric (R : ℕ) (hR : 0 < R) (u v : graph1) :
    inner ℝ (cubeG R hR u) v = inner ℝ u (cubeG R hR v) := by
  change inner ℝ (cubeG R hR u).val v.val = inner ℝ u.val (cubeG R hR v).val
  rw [PiLp.inner_apply,PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro s _
  rw [cubeG_slot,cubeG_slot,cubeP_symmetric]
private theorem cubeG_idempotent (R : ℕ) (hR : 0 < R) (u : graph1) :
    cubeG R hR (cubeG R hR u) = cubeG R hR u := by
  apply read0_injective
  rw [cubeG_read,cubeG_read]
  exact real_projection_idempotent R _ (cubeData R hR).coeff (cubeData R hR).realValue _
private theorem cubes_determine_functional (L : graph1 →L[ℝ] ℝ)
    (hL : ∀ R (hR : 0 < R) v, L (cubeG R hR v) = 0) : L = 0 := by
  let w := (InnerProductSpace.toDual ℝ graph1).symm L
  have hw (v : graph1) : inner ℝ w v = L v := InnerProductSpace.toDual_symm_apply
  have hzero (R : ℕ) (hR : 0 < R) : cubeG R hR w = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [cubeG_symmetric,cubeG_idempotent,hw]
    exact hL R hR w
  have hz : w = 0 := by
    apply read0_injective
    rw [map_zero]
    apply fcRead_separates
    intro r k
    obtain ⟨R,hR,hk⟩ := some_mode_bound k
    have hh := congrArg (fun z : graph1 => fcRead r k (read0 z)) (hzero R hR)
    rw [cubeG_read,cubeP_coeff,if_pos hk,map_zero,map_zero] at hh
    exact hh
  ext v
  rw [← hw,hz,inner_zero_left]
  rfl
private theorem weak_test_on_cubes (u f : H12) (Q : graph1 →L[ℝ] H12)
    (hw : ∀ R (hR : 0 < R) v, inner ℝ u (Q (cubeG R hR v)) = inner ℝ f (read0 (cubeG R hR v))) :
    ∀ v : graph1, inner ℝ u (Q v) = inner ℝ f (read0 v) := by
  let L := (innerSL ℝ u).comp Q-(innerSL ℝ f).comp read0
  have he : L = 0 := cubes_determine_functional L (by intro R hR v; exact sub_eq_zero.mpr (hw R hR v))
  intro v
  have hh := congrArg (fun z : graph1 →L[ℝ] ℝ => z v) he
  exact sub_eq_zero.mp hh
private theorem cube_derivatives_lift (R : ℕ) (hR : 0 < R) (v : graph1) (j : Fin 4) :
    ∃ d : graph1, read0 d = graphDerivative j (cubeG R hR v) := by
  apply graph1_of_derivative_coefficients
  intro r i
  apply memℓp_gen
  apply summable_of_ne_finset_zero (s := modes R)
  intro k hk
  have hj := ((graph1_mem _).mp (cubeG R hR v).property) r j k
  change fcRead r k (graphDerivative j (cubeG R hR v)) = frequency j k * fcRead r k (read0 (cubeG R hR v)) at hj
  rw [hj,cubeG_read,cubeP_coeff,if_neg hk,mul_zero,mul_zero,norm_zero]
  simp
private theorem graph_derivatives_commute (v : graph1) (d : Fin 4 → graph1)
    (hd : ∀ j, read0 (d j) = graphDerivative j v) (i j : Fin 4) :
    graphDerivative i (d j) = graphDerivative j (d i) := by
  apply sub_eq_zero.mp
  apply fcRead_separates
  intro r k
  rw [map_sub]
  have hi := ((graph1_mem _).mp (d i).property) r j k
  have hj := ((graph1_mem _).mp (d j).property) r i k
  change fcRead r k (graphDerivative j (d i)) = frequency j k * fcRead r k (read0 (d i)) at hi
  change fcRead r k (graphDerivative i (d j)) = frequency i k * fcRead r k (read0 (d j)) at hj
  rw [hj,hi,hd,hd]
  have hi0 := ((graph1_mem _).mp v.property) r i k
  have hj0 := ((graph1_mem _).mp v.property) r j k
  change fcRead r k (graphDerivative i v) = frequency i k * fcRead r k (read0 v) at hi0
  change fcRead r k (graphDerivative j v) = frequency j k * fcRead r k (read0 v) at hj0
  rw [hi0,hj0]
  ring

private def directionalCoefficient (a : E4 → End12) (j : Fin 4) : E4 → End12 :=
  fun x => fderiv ℝ a x (EuclideanSpace.single j 1)
private def directionalOperator (A : Fin 4 → E4 → End12) (hA : ∀ i, ContDiff ℝ ∞ (A i))
    (B : E4 → End12) (hB : ContDiff ℝ ∞ B) (j : Fin 4) : graph1 →L[ℝ] H12 :=
  periodicDifferential (fun i => directionalCoefficient (A i) j)
    (fun i => (derivative_smooth (A i) (hA i) j).continuous)
    (directionalCoefficient B j) (derivative_smooth B hB j).continuous
private def liftedDifferential (A : Fin 4 → E4 → End12) (hA : ∀ i, ContDiff ℝ ∞ (A i))
    (hpA : ∀ i n x, A i (x+lattice n) = A i x) (B : E4 → End12) (hB : ContDiff ℝ ∞ B)
    (hpB : ∀ n x, B (x+lattice n) = B x) (v : graph1) (d : Fin 4 → graph1) : graph1 :=
  (∑ i : Fin 4, graphMultiplier (A i) (hA i) (hpA i) (d i)) + graphMultiplier B hB hpB v
private theorem liftedDifferential_read (A : Fin 4 → E4 → End12) (hA : ∀ i, ContDiff ℝ ∞ (A i))
    (hpA : ∀ i n x, A i (x+lattice n) = A i x) (B : E4 → End12) (hB : ContDiff ℝ ∞ B)
    (hpB : ∀ n x, B (x+lattice n) = B x) (v : graph1) (d : Fin 4 → graph1)
    (hd : ∀ j, read0 (d j) = graphDerivative j v) :
    read0 (liftedDifferential A hA hpA B hB hpB v d) =
      periodicDifferential A (fun i => (hA i).continuous) B hB.continuous v := by
  change read0 ((∑ i : Fin 4, graphMultiplier (A i) (hA i) (hpA i) (d i))+graphMultiplier B hB hpB v) = _
  rw [map_add,map_sum]
  simp only [(graphMultiplier_values _ _ _ _).1,hd]
  rfl
private theorem liftedDifferential_derivative (A : Fin 4 → E4 → End12) (hA : ∀ i, ContDiff ℝ ∞ (A i))
    (hpA : ∀ i n x, A i (x+lattice n) = A i x) (B : E4 → End12) (hB : ContDiff ℝ ∞ B)
    (hpB : ∀ n x, B (x+lattice n) = B x) (v : graph1) (d : Fin 4 → graph1)
    (hd : ∀ j, read0 (d j) = graphDerivative j v) (j : Fin 4) :
    graphDerivative j (liftedDifferential A hA hpA B hB hpB v d) =
      periodicDifferential A (fun i => (hA i).continuous) B hB.continuous (d j) + directionalOperator A hA B hB j v := by
  change graphDerivative j ((∑ i : Fin 4, graphMultiplier (A i) (hA i) (hpA i) (d i))+graphMultiplier B hB hpB v) = _
  rw [map_add,map_sum]
  simp only [(graphMultiplier_values _ _ _ _).2,hd]
  simp_rw [graph_derivatives_commute v d hd j]
  change (∑ i : Fin 4, (coefficientMultiplier (A i) (hA i).continuous (graphDerivative i (d j)) +
    coefficientMultiplier (directionalCoefficient (A i) j) (derivative_smooth (A i) (hA i) j).continuous (graphDerivative i v))) +
    (coefficientMultiplier B hB.continuous (graphDerivative j v) +
    coefficientMultiplier (directionalCoefficient B j) (derivative_smooth B hB j).continuous (read0 v)) = _
  simp only [directionalOperator,periodicDifferential,_root_.sum_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,Finset.sum_add_distrib,hd]
  abel
private theorem adjointLower_smooth (A : Fin 4 → E4 → End12) (hA : ∀ i, ContDiff ℝ ∞ (A i))
    (B : E4 → End12) (hB : ContDiff ℝ ∞ B) : ContDiff ℝ ∞ (adjointLower A B) := by
  apply (adjointReal.contDiff.comp hB).sub
  apply ContDiff.sum
  intro i _
  exact adjointReal.contDiff.comp (derivative_smooth (A i) (hA i) i)
private theorem adjointLower_periodic (A : Fin 4 → E4 → End12) (hA : ∀ i, ContDiff ℝ ∞ (A i))
    (hpA : ∀ i n x, A i (x+lattice n) = A i x) (B : E4 → End12)
    (hpB : ∀ n x, B (x+lattice n) = B x) : ∀ n x, adjointLower A B (x+lattice n) = adjointLower A B x := by
  intro n x
  unfold adjointLower
  rw [hpB]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [derivative_periodic (A i) (hA i) (hpA i) i]
private theorem formalAdjoint_lifts (A : Fin 4 → E4 → End12) (hA : ∀ i, ContDiff ℝ ∞ (A i))
    (hpA : ∀ i n x, A i (x+lattice n) = A i x) (B : E4 → End12) (hB : ContDiff ℝ ∞ B)
    (hpB : ∀ n x, B (x+lattice n) = B x) (v : graph1) (d : Fin 4 → graph1)
    (hd : ∀ j, read0 (d j) = graphDerivative j v) :
    ∃ q : graph1, read0 q = periodicFormalAdjoint A hA B hB.continuous v := by
  let Ast (i : Fin 4) (x : E4) := -(A i x).adjoint
  have hast (i : Fin 4) : ContDiff ℝ ∞ (Ast i) := (adjointReal.contDiff.comp (hA i)).neg
  have hpast : ∀ i n x, Ast i (x+lattice n) = Ast i x := by intro i n x; dsimp only [Ast]; rw [hpA]
  exact ⟨liftedDifferential Ast hast hpast (adjointLower A B) (adjointLower_smooth A hA B hB)
    (adjointLower_periodic A hA hpA B hpB) v d,
    liftedDifferential_read Ast hast hpast (adjointLower A B) (adjointLower_smooth A hA B hB)
      (adjointLower_periodic A hA hpA B hpB) v d hd⟩

private theorem directionalCoefficient_mixed (a : E4 → End12) (ha : ContDiff ℝ ∞ a)
    (i j : Fin 4) (x : E4) : directionalCoefficient (directionalCoefficient a i) j x =
      directionalCoefficient (directionalCoefficient a j) i x := by
  have hf : ContDiff ℝ ∞ (fderiv ℝ a) := contDiffOn_univ.mp
    (ha.contDiffOn.fderiv_of_isOpen isOpen_univ (by simp))
  have hs : IsSymmSndFDerivAt ℝ a x := ha.contDiffAt.isSymmSndFDerivAt (by simp)
  unfold directionalCoefficient
  rw [fderiv_clm_apply (hf.differentiable (by simp) x) (differentiableAt_const (EuclideanSpace.single i 1)),
    fderiv_clm_apply (hf.differentiable (by simp) x) (differentiableAt_const (EuclideanSpace.single j 1))]
  have hi0 := (hasFDerivAt_const (𝕜 := ℝ) (EuclideanSpace.single i (1 : ℝ)) x).fderiv
  have hj0 := (hasFDerivAt_const (𝕜 := ℝ) (EuclideanSpace.single j (1 : ℝ)) x).fderiv
  simp only [hi0,hj0,ContinuousLinearMap.comp_zero,zero_add]
  exact hs (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
private theorem directionalCoefficient_adjoint (a : E4 → End12) (ha : ContDiff ℝ ∞ a)
    (j : Fin 4) (x : E4) : directionalCoefficient (fun x => (a x).adjoint) j x =
      (directionalCoefficient a j x).adjoint := adjoint_derivative a ha x j
private theorem directionalCoefficient_neg_adjoint (a : E4 → End12) (ha : ContDiff ℝ ∞ a)
    (j : Fin 4) (x : E4) : directionalCoefficient (fun x => -(a x).adjoint) j x =
      -(directionalCoefficient a j x).adjoint := by
  unfold directionalCoefficient
  have h := (adjointReal.hasFDerivAt.comp x (ha.differentiable (by simp) x).hasFDerivAt).neg
  change fderiv ℝ (-adjointReal ∘ a) x (EuclideanSpace.single j 1) = _
  rw [h.fderiv]
  rfl
private theorem directionalCoefficient_adjointLower (A : Fin 4 → E4 → End12)
    (hA : ∀ i, ContDiff ℝ ∞ (A i)) (B : E4 → End12) (hB : ContDiff ℝ ∞ B) (j : Fin 4) (x : E4) :
    directionalCoefficient (adjointLower A B) j x = adjointLower
      (fun i => directionalCoefficient (A i) j) (directionalCoefficient B j) x := by
  have ht (i : Fin 4) : HasFDerivAt (fun x => (directionalCoefficient (A i) i x).adjoint)
      (adjointReal.comp (fderiv ℝ (directionalCoefficient (A i) i) x)) x :=
    adjointReal.hasFDerivAt.comp x ((derivative_smooth (A i) (hA i) i).differentiable (by simp) x).hasFDerivAt
  have hb := adjointReal.hasFDerivAt.comp x (hB.differentiable (by simp) x).hasFDerivAt
  have h := hb.sub (HasFDerivAt.sum (fun i (_ : i ∈ Finset.univ) => ht i))
  change HasFDerivAt (adjointLower A B) _ x at h
  change fderiv ℝ (adjointLower A B) x (EuclideanSpace.single j 1) = _
  rw [h.fderiv]
  change (directionalCoefficient B j x).adjoint -
    (∑ i : Fin 4, adjointReal.comp (fderiv ℝ (directionalCoefficient (A i) i) x)) (EuclideanSpace.single j 1) = _
  rw [_root_.sum_apply]
  change (directionalCoefficient B j x).adjoint -
    ∑ i : Fin 4, (directionalCoefficient (directionalCoefficient (A i) i) j x).adjoint = _
  unfold adjointLower
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [directionalCoefficient_mixed (A i) (hA i) i j x]
  rfl
private theorem differentiated_adjoint (A : Fin 4 → E4 → End12) (hA : ∀ i, ContDiff ℝ ∞ (A i))
    (B : E4 → End12) (hB : ContDiff ℝ ∞ B) (j : Fin 4) :
    directionalOperator (fun i x => -(A i x).adjoint) (fun i => (adjointReal.contDiff.comp (hA i)).neg)
      (adjointLower A B) (adjointLower_smooth A hA B hB) j =
    periodicFormalAdjoint (fun i => directionalCoefficient (A i) j) (fun i => derivative_smooth (A i) (hA i) j)
      (directionalCoefficient B j) (derivative_smooth B hB j).continuous := by
  have ha : (fun i => directionalCoefficient (fun x => -(A i x).adjoint) j) =
      (fun i x => -(directionalCoefficient (A i) j x).adjoint) := by
    funext i x
    exact directionalCoefficient_neg_adjoint (A i) (hA i) j x
  have hb : directionalCoefficient (adjointLower A B) j = adjointLower
      (fun i => directionalCoefficient (A i) j) (directionalCoefficient B j) :=
    funext (directionalCoefficient_adjointLower A hA B hB j)
  unfold directionalOperator periodicFormalAdjoint
  congr 1
private theorem formalAdjoint_derivative_lifts (A : Fin 4 → E4 → End12) (hA : ∀ i, ContDiff ℝ ∞ (A i))
    (hpA : ∀ i n x, A i (x+lattice n) = A i x) (B : E4 → End12) (hB : ContDiff ℝ ∞ B)
    (hpB : ∀ n x, B (x+lattice n) = B x) (v : graph1) (d : Fin 4 → graph1)
    (hd : ∀ j, read0 (d j) = graphDerivative j v) :
    ∃ q : graph1, read0 q = periodicFormalAdjoint A hA B hB.continuous v ∧
      ∀ j, graphDerivative j q = periodicFormalAdjoint A hA B hB.continuous (d j) +
        periodicFormalAdjoint (fun i => directionalCoefficient (A i) j) (fun i => derivative_smooth (A i) (hA i) j)
          (directionalCoefficient B j) (derivative_smooth B hB j).continuous v := by
  let Ast (i : Fin 4) (x : E4) := -(A i x).adjoint
  have hast (i : Fin 4) : ContDiff ℝ ∞ (Ast i) := (adjointReal.contDiff.comp (hA i)).neg
  have hpast : ∀ i n x, Ast i (x+lattice n) = Ast i x := by intro i n x; dsimp only [Ast]; rw [hpA]
  let q := liftedDifferential Ast hast hpast (adjointLower A B) (adjointLower_smooth A hA B hB)
    (adjointLower_periodic A hA hpA B hpB) v d
  refine ⟨q,liftedDifferential_read _ _ _ _ _ _ v d hd,?_⟩
  intro j
  have hh := liftedDifferential_derivative Ast hast hpast (adjointLower A B) (adjointLower_smooth A hA B hB)
    (adjointLower_periodic A hA hpA B hpB) v d hd j
  rw [differentiated_adjoint A hA B hB j] at hh
  exact hh

run_cmd recordBoundary "ACTUAL_H2_WEAK_COMMUTATORS_BEGIN"
private theorem weak_derivative_equation (A : Fin 4 → E4 → End12) (hA : ∀ i, ContDiff ℝ ∞ (A i))
    (hpA : ∀ i n x, A i (x+lattice n) = A i x) (B : E4 → End12) (hB : ContDiff ℝ ∞ B)
    (hpB : ∀ n x, B (x+lattice n) = B x) (u v : graph1)
    (he : periodicDifferential A (fun i => (hA i).continuous) B hB.continuous u = read0 v) (j : Fin 4) :
    ∀ w : graph1, inner ℝ (graphDerivative j u) (periodicFormalAdjoint A hA B hB.continuous w) =
      inner ℝ (graphDerivative j v-directionalOperator A hA B hB j u) (read0 w) := by
  apply weak_test_on_cubes
  intro R hR w
  let t := cubeG R hR w
  have hdl (i : Fin 4) : ∃ d : graph1, read0 d = graphDerivative i t := cube_derivatives_lift R hR w i
  choose d hd using hdl
  obtain ⟨q,hq,hDq⟩ := formalAdjoint_derivative_lifts A hA hpA B hB hpB t d hd
  have hp1 := periodicDifferential_integration_by_parts A hA hpA B hB.continuous u (d j)
  have hp2 := periodicDifferential_integration_by_parts
    (fun i => directionalCoefficient (A i) j) (fun i => derivative_smooth (A i) (hA i) j)
    (fun i => derivative_periodic (A i) (hA i) (hpA i) j)
    (directionalCoefficient B j) (derivative_smooth B hB j).continuous u t
  change inner ℝ (graphDerivative j u) (periodicFormalAdjoint A hA B hB.continuous t) = _
  rw [← hq,graphDerivative_integration_by_parts,hDq,inner_add_right,inner_sub_left]
  have hiv := graphDerivative_integration_by_parts v t j
  rw [he,hd] at hp1
  change inner ℝ (directionalOperator A hA B hB j u) (read0 t) = _ at hp2
  rw [hp1.symm,hp2.symm]
  linarith only [hiv]
private theorem graph2_of_derivative_lifts (u : graph1) (d : Fin 4 → graph1)
    (hd : ∀ j, read0 (d j) = graphDerivative j u) :
    ∃ z : graph2, lower21 z = u ∧ ‖z‖ ≤ ‖u‖ + ∑ j : Fin 4, ‖d j‖ := by
  let z : W2 := WithLp.toLp 2 (fun s : SecondSlots => s.elim (read0 u)
    (fun ij => ij.2.elim (read0 (d ij.1)) (fun j => graphDerivative j (d ij.1))))
  have hz : z ∈ graph2 := by
    rw [graph2_mem]
    constructor
    · intro r i k
      change fcRead r k (read0 (d i)) = frequency i k * fcRead r k (read0 u)
      rw [hd]
      exact ((graph1_mem _).mp u.property) r i k
    · intro r i j k
      exact ((graph1_mem _).mp (d i).property) r j k
  have he : lower21 ⟨z,hz⟩ = u := by
    apply read0_injective
    rfl
  have hn : ‖z‖^2 = ‖read0 u‖^2+∑ j : Fin 4, ‖d j‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_option,Fintype.sum_prod_type]
    change ‖read0 u‖^2 + ∑ i : Fin 4, ∑ t : FirstSlots, ‖t.elim (read0 (d i)) (fun j => graphDerivative j (d i))‖^2 = _
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Fintype.sum_option]
    exact (graph1_norm_sq (d i)).symm
  have hJ : ‖read0 u‖ ≤ ‖u‖ := PiLp.norm_apply_le u.val none
  have hs : (∑ j : Fin 4, ‖d j‖^2) ≤ (∑ j : Fin 4, ‖d j‖)^2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)
  refine ⟨⟨z,hz⟩,he,?_⟩
  change ‖z‖ ≤ ‖u‖ + ∑ j : Fin 4, ‖d j‖
  have hs0 : 0 ≤ ∑ j : Fin 4, ‖d j‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  nlinarith [sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr hJ,
    norm_nonneg z,norm_nonneg u,mul_nonneg (norm_nonneg u) hs0]
private theorem regularity_from_maximal_domain (A : Fin 4 → E4 → End12)
    (hA : ∀ i, ContDiff ℝ ∞ (A i)) (hpA : ∀ i n x, A i (x+lattice n) = A i x)
    (B : E4 → End12) (hB : ContDiff ℝ ∞ B) (hpB : ∀ n x, B (x+lattice n) = B x)
    (c : ℝ) (hc : 0 < c)
    (hcoer : ∀ u : graph1, ‖u‖ ≤ c*(‖periodicDifferential A (fun i => (hA i).continuous) B hB.continuous u‖+‖read0 u‖))
    (hmax : ∀ u f : H12, (∀ v : graph1, inner ℝ u (periodicFormalAdjoint A hA B hB.continuous v) =
      inner ℝ f (read0 v)) ↔ ∃ x : graph1, read0 x = u ∧ periodicDifferential A (fun i => (hA i).continuous) B hB.continuous x = f) :
    ∃ C > 0, ∀ u v : graph1, periodicDifferential A (fun i => (hA i).continuous) B hB.continuous u = read0 v →
      ∃ z : graph2, lower21 z = u ∧ ‖z‖ ≤ C*(‖u‖+‖v‖) := by
  let C := 1+∑ j : Fin 4, c*(‖graphDerivative j‖+‖directionalOperator A hA B hB j‖+‖graphDerivative j‖)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro u v he
  have hex (j : Fin 4) := (hmax (graphDerivative j u) (graphDerivative j v-directionalOperator A hA B hB j u)).mp
    (weak_derivative_equation A hA hpA B hB hpB u v he j)
  choose d hd hPd using hex
  obtain ⟨z,hz,hzb⟩ := graph2_of_derivative_lifts u d hd
  refine ⟨z,hz,hzb.trans ?_⟩
  have hb (j : Fin 4) : ‖d j‖ ≤ c*(‖graphDerivative j‖+‖directionalOperator A hA B hB j‖+‖graphDerivative j‖)*(‖u‖+‖v‖) := by
    calc
      ‖d j‖ ≤ c*(‖periodicDifferential A (fun i => (hA i).continuous) B hB.continuous (d j)‖+‖read0 (d j)‖) := hcoer _
      _ = c*(‖graphDerivative j v-directionalOperator A hA B hB j u‖+‖graphDerivative j u‖) := by rw [hd,hPd]
      _ ≤ c*(‖graphDerivative j v‖+‖directionalOperator A hA B hB j u‖+‖graphDerivative j u‖) := by gcongr; exact norm_sub_le _ _
      _ ≤ c*(‖graphDerivative j‖*‖v‖+‖directionalOperator A hA B hB j‖*‖u‖+‖graphDerivative j‖*‖u‖) := by
        gcongr
        · exact (graphDerivative j).le_opNorm v
        · exact (directionalOperator A hA B hB j).le_opNorm u
        · exact (graphDerivative j).le_opNorm u
      _ ≤ _ := by nlinarith [mul_nonneg (norm_nonneg (directionalOperator A hA B hB j)) (norm_nonneg v),mul_nonneg (norm_nonneg (graphDerivative j)) (norm_nonneg u),mul_nonneg (norm_nonneg (graphDerivative j)) (norm_nonneg v)]
  have hs := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hb j)
  rw [← Finset.sum_mul] at hs
  dsimp only [C]
  nlinarith only [hs,norm_nonneg v]

private theorem actual_two_H2_estimates (A : Fin 4 → E4 → End12) (hA : ∀ i, ContDiff ℝ ∞ (A i))
    (hpA : ∀ i n x, A i (x+lattice n) = A i x)
    (hsmall : ∀ i x, ‖A i x-principalCoefficient 1 i‖ ≤ (1/16:ℝ))
    (B : E4 → End12) (hB : ContDiff ℝ ∞ B) (hpB : ∀ n x, B (x+lattice n) = B x) :
    let P := periodicDifferential A (fun i => (hA i).continuous) B hB.continuous
    let Q := periodicFormalAdjoint A hA B hB.continuous
    ∃ C > 0, ∀ u v : graph1,
      (P u = read0 v → ∃ z : graph2, lower21 z = u ∧ ‖z‖ ≤ C*(‖u‖+‖v‖)) ∧
      (Q u = read0 v → ∃ z : graph2, lower21 z = u ∧ ‖z‖ ≤ C*(‖u‖+‖v‖)) := by
  intro P Q
  obtain ⟨_,_,_,_,c,hc,hcoer⟩ := actual_first_order_estimates A hA hsmall B hB.continuous
  have hmax := actual_maximal_domains A hA hpA hsmall B hB.continuous
  obtain ⟨Cp,hCp,hregP⟩ := regularity_from_maximal_domain A hA hpA B hB hpB c hc
    (fun u => (hcoer u).1) (fun u f => (hmax u f).1)
  let Ast (i : Fin 4) (x : E4) := -(A i x).adjoint
  have hast (i : Fin 4) : ContDiff ℝ ∞ (Ast i) := (adjointReal.contDiff.comp (hA i)).neg
  have hpast : ∀ i n x, Ast i (x+lattice n) = Ast i x := by intro i n x; dsimp only [Ast]; rw [hpA]
  let Bst := adjointLower A B
  have hbst : ContDiff ℝ ∞ Bst := adjointLower_smooth A hA B hB
  have hpbst : ∀ n x, Bst (x+lattice n) = Bst x := adjointLower_periodic A hA hpA B hpB
  have hQ : periodicDifferential Ast (fun i => (hast i).continuous) Bst hbst.continuous = Q := rfl
  let Qstar := periodicFormalAdjoint Ast hast Bst hbst.continuous
  have hpair := periodicDifferential_integration_by_parts A hA hpA B hB.continuous
  have hpairQ := periodicDifferential_integration_by_parts Ast hast hpast Bst hbst.continuous
  have hstar : Qstar = P := by
    apply ContinuousLinearMap.ext
    intro u
    apply sub_eq_zero.mp
    apply read0_inner_separates
    intro v
    rw [inner_sub_left]
    apply sub_eq_zero.mpr
    have hp := hpair u v
    have hq := hpairQ v u
    rw [hQ] at hq
    calc
      inner ℝ (Qstar u) (read0 v) = inner ℝ (read0 v) (Qstar u) := real_inner_comm _ _
      _ = inner ℝ (Q v) (read0 u) := hq.symm
      _ = inner ℝ (read0 u) (Q v) := real_inner_comm _ _
      _ = inner ℝ (P u) (read0 v) := hp.symm
  have hmaxQ : ∀ u f : H12,
      (∀ v : graph1, inner ℝ u (Qstar v) = inner ℝ f (read0 v)) ↔
        ∃ x : graph1, read0 x = u ∧ periodicDifferential Ast (fun i => (hast i).continuous) Bst hbst.continuous x = f := by
    intro u f
    rw [hstar,hQ]
    exact (hmax u f).2
  obtain ⟨Cq,hCq,hregQ⟩ := regularity_from_maximal_domain Ast hast hpast Bst hbst hpbst c hc
    (by intro u; rw [hQ]; exact (hcoer u).2) hmaxQ
  refine ⟨max Cp Cq,hCp.trans_le (le_max_left _ _),?_⟩
  intro u v
  constructor
  · intro he
    obtain ⟨z,hz,hzb⟩ := hregP u v he
    exact ⟨z,hz,hzb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩
  · intro he
    obtain ⟨z,hz,hzb⟩ := hregQ u v (by rw [hQ]; exact he)
    exact ⟨z,hz,hzb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩
end SecondGraphRegularity






run_cmd recordBoundary "AGY17_DECL_0_BEGIN"

 theorem original_body_chart_real_riesz_parametrices_with_exact_compact_defects :
    let E := EuclideanSpace ℝ (Fin 4)
    let I := Fin 3 × Fin 4
    let C := EuclideanSpace ℝ I
    let M := C →L[ℝ] C
    let G4 := Matrix (Fin 4) (Fin 4) ℝ
    let d := fun (j : Fin 4) => EuclideanSpace.single j (1 : ℝ)
    let w := 2 * Real.pi
    let box := {x : E | ∀ j : Fin 4, WithLp.ofLp x j ∈ Ioo (-Real.pi) Real.pi}
    let closedBox := {x : E | ∀ j : Fin 4, WithLp.ofLp x j ∈ Icc (-Real.pi) Real.pi}
    let haarBox := {x : E | ∀ j : Fin 4, WithLp.ofLp x j ∈ Ioc (-Real.pi) Real.pi}
    let Hodge := FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient
    let b := fun r : Fin 3 => (Fin.castLE (by decide : 3 ≤ 6) r : Fin 6)
    let raw := fun (g : G4) (r j i : Fin 4) =>
      Fin.cases (-(g⁻¹ j i)) (fun q : Fin 3 =>
        ∑ k : Fin 6, ((if k = b q then 1 else 0) + Hodge g (b q) k) *
          ((if j = ASDGeometry.pairFirst k ∧ i = ASDGeometry.pairSecond k then 1 else 0) -
           (if j = ASDGeometry.pairSecond k ∧ i = ASDGeometry.pairFirst k then 1 else 0))) r
    let a := fun (g : G4) (j : Fin 4) =>
      Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ)
        (fun (r s : I) => if r.1 = s.1 then
          Fin.cases (-1 : ℝ) (fun _ : Fin 3 => 1) r.2 * raw g r.2 j s.2 else 0)
    let a0 := a (1 : G4)
    letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
    let T := UnitAddTorus (Fin 4)
    let ν : Measure T := volume
    let readBox := fun (z : T) =>
      (WithLp.toLp 2 (w • (UnitAddTorus.measurableEquivPiIoc
        (fun _ : Fin 4 => -(1 / 2 : ℝ)) z).1) : E)
    let toT := fun (x : E) (j : Fin 4) => ((WithLp.ofLp x j / w : ℝ) : UnitAddCircle)
    let H := Lp C 2 ν
    let W1 := PiLp 2 (fun _ : Option (Fin 4) => H)
    let W2 := PiLp 2 (fun _ : Option (Fin 4 × Option (Fin 4)) => H)
    let fc := fun (f : H) (r : I) (k : Fin 4 → ℤ) =>
      UnitAddTorus.mFourierCoeff (fun z : T => (WithLp.ofLp (f z) r : ℂ)) k
    let mult := fun (j : Fin 4) (k : Fin 4 → ℤ) => Complex.I * (k j : ℂ)
    let jet1 := fun (u : W1) => ∀ (r : I) (j : Fin 4) (k : Fin 4 → ℤ),
      fc (WithLp.ofLp u (some j)) r k = mult j k * fc (WithLp.ofLp u none) r k
    let jet2 := fun (u : W2) =>
      (∀ (r : I) (i : Fin 4) (k : Fin 4 → ℤ),
        fc (WithLp.ofLp u (some (i, none))) r k = mult i k * fc (WithLp.ofLp u none) r k) ∧
      (∀ (r : I) (i j : Fin 4) (k : Fin 4 → ℤ),
        fc (WithLp.ofLp u (some (i, some j))) r k =
          mult j k * fc (WithLp.ofLp u (some (i, none))) r k)
    ∀ (κ : Fin 3 → Fin 3 → Fin 3 → ℝ),
    ∃ δ > 0, ∀ (U K : Set E) (g : E → G4)
      (Γ : E → Fin 4 → Fin 4 → Fin 4 → ℝ)
      (Aref : E → Fin 3 → Fin 4 → ℝ) (φ : E → ℝ),
    IsOpen U → IsCompact K → K ⊆ U → U ⊆ box →
    ContDiffOn ℝ ∞ g U → ContDiffOn ℝ ∞ Γ U →
    ContDiffOn ℝ ∞ Aref U → ContDiffOn ℝ ∞ φ U →
    (∀ x ∈ U, (g x).PosDef ∧ ‖g x - 1‖ < δ ∧ 0 < φ x) →
    let Aphys := fun (j : Fin 4) (x : E) => a (g x) j
    let cov := fun (j : Fin 4) (x : E) =>
      Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ) (fun (r s : I) =>
        (if r.2 = s.2 then ∑ c : Fin 3, κ r.1 c s.1 * Aref x c j else 0) -
        (if r.1 = s.1 then Γ x j r.2 s.2 else 0))
    let lower := fun x => ∑ j : Fin 4, (Aphys j x).comp
      (cov j x + (fderiv ℝ φ x (d j) / φ x) • ContinuousLinearMap.id ℝ C)
    ∃ θ : E → ℝ, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ U ∧
      (∀ x, θ x ∈ Icc (0 : ℝ) 1) ∧ K ⊆ interior {x : E | θ x = 1} ∧
    ∃ (Aper : Fin 4 → E → M) (Bper : E → M),
      (∀ j, ContDiff ℝ ∞ (Aper j)) ∧ ContDiff ℝ ∞ Bper ∧
      (∀ (n : Fin 4 → ℤ) x,
        let t : E := WithLp.toLp 2 (fun i => w * (n i : ℝ))
        (∀ j, Aper j (x + t) = Aper j x) ∧ Bper (x + t) = Bper x) ∧
      (∀ x ∈ closedBox, (∀ j, Aper j x = a0 j + θ x • (Aphys j x - a0 j)) ∧
        Bper x = θ x • lower x) ∧
      (∀ j x, ‖Aper j x - a0 j‖ ≤ (1 / 16 : ℝ)) ∧
      MeasurePreserving readBox ν (ENNReal.ofReal ((w ^ 4)⁻¹) • (volume : Measure E).restrict haarBox) ∧
      (∀ x ∈ haarBox, readBox (toT x) = x) ∧
    ∃ (S1 : Submodule ℝ W1) (S2 : Submodule ℝ W2),
      IsClosed (S1 : Set W1) ∧ IsClosed (S2 : Set W2) ∧
      (∀ u : W1, u ∈ S1 ↔ jet1 u) ∧ (∀ u : W2, u ∈ S2 ↔ jet2 u) ∧
    ∃ (J : S1 →L[ℝ] H) (I21 : S2 →L[ℝ] S1) (P Pstar : S1 →L[ℝ] H),
      Function.Injective J ∧
      (∀ u : S1, J u = WithLp.ofLp (u : W1) none) ∧
      (∀ z : S2, J (I21 z) = WithLp.ofLp (z : W2) none ∧ ∀ j : Fin 4,
        WithLp.ofLp (I21 z : W1) (some j) = WithLp.ofLp (z : W2) (some (j, none))) ∧
      (∀ u : S1, (fun z => P u z) =ᵐ[ν] fun z =>
        (∑ j : Fin 4, Aper j (readBox z) (WithLp.ofLp (u : W1) (some j) z)) +
          Bper (readBox z) (J u z)) ∧
      (∀ v : S1, (fun z => Pstar v z) =ᵐ[ν] fun z =>
        -(∑ j : Fin 4, (Aper j (readBox z)).adjoint (WithLp.ofLp (v : W1) (some j) z)) +
          ((Bper (readBox z)).adjoint -
            ∑ j : Fin 4, (fderiv ℝ (Aper j) (readBox z) (d j)).adjoint) (J v z)) ∧
      (∀ u v : S1, inner ℝ (P u) (J v) = inner ℝ (J u) (Pstar v)) ∧
      (∀ f : E → C, ContDiff ℝ ∞ f → HasCompactSupport f →
        tsupport f ⊆ interior {x : E | θ x = 1} ∩ U →
        ∃ u : S1, (fun z => J u z) =ᵐ[ν] f ∘ readBox ∧
        (∀ j : Fin 4, (fun z => WithLp.ofLp (u : W1) (some j) z) =ᵐ[ν]
          fun z => fderiv ℝ f (readBox z) (d j)) ∧
        (fun z => P u z) =ᵐ[ν] fun z =>
          (∑ j : Fin 4, Aphys j (readBox z) (fderiv ℝ f (readBox z) (d j))) +
            lower (readBox z) (f (readBox z))) ∧
      (∃ c > 0, ∀ u : S1, ‖u‖ ≤ c * (‖P u‖ + ‖J u‖) ∧
        ‖u‖ ≤ c * (‖Pstar u‖ + ‖J u‖)) ∧
      (∀ u f : H,
        ((∀ v : S1, inner ℝ u (Pstar v) = inner ℝ f (J v)) ↔
          ∃ x : S1, J x = u ∧ P x = f) ∧
        ((∀ v : S1, inner ℝ u (P v) = inner ℝ f (J v)) ↔
          ∃ x : S1, J x = u ∧ Pstar x = f)) ∧
      (∃ c > 0, ∀ u v : S1,
        (P u = J v → ∃ z : S2, I21 z = u ∧ ‖z‖ ≤ c * (‖u‖ + ‖v‖)) ∧
        (Pstar u = J v → ∃ z : S2, I21 z = u ∧ ‖z‖ ≤ c * (‖u‖ + ‖v‖))) ∧
      (∀ R : ℕ, 0 < R →
        let modes := Fintype.piFinset (fun _ : Fin 4 => Finset.Icc (-(R : ℤ)) (R : ℤ))
        ∃ (F10 : S1 →L[ℝ] H) (F21 : S2 →L[ℝ] S1),
          FiniteDimensional ℝ F10.range ∧ FiniteDimensional ℝ F21.range ∧
          (∀ (u : S1) (r : I) (k : Fin 4 → ℤ),
            fc (F10 u) r k = if k ∈ modes then fc (J u) r k else 0) ∧
          (∀ (z : S2) (j : Option (Fin 4)) (r : I) (k : Fin 4 → ℤ),
            fc (WithLp.ofLp (F21 z : W1) j) r k =
              if k ∈ modes then fc (WithLp.ofLp (I21 z : W1) j) r k else 0) ∧
          ‖J - F10‖ ≤ (R : ℝ)⁻¹ ∧ ‖I21 - F21‖ ≤ (R : ℝ)⁻¹) ∧
    ∃ (GS GT : H →L[ℝ] S2) (RL RR : H →L[ℝ] S1),
      (∀ (f : H) (v : S1), inner ℝ (P (I21 (GS f))) (P v) +
        inner ℝ (J (I21 (GS f))) (J v) = inner ℝ f (J v)) ∧
      (∀ (f : H) (v : S1), inner ℝ (Pstar (I21 (GT f))) (Pstar v) +
        inner ℝ (J (I21 (GT f))) (J v) = inner ℝ f (J v)) ∧
      (∀ (y : H) (v : S1), inner ℝ (P (RL y)) (P v) +
        inner ℝ (J (RL y)) (J v) = inner ℝ y (P v)) ∧
      (∀ y : H, J (RR y) = Pstar (I21 (GT y))) ∧
      let EX := ContinuousLinearMap.id ℝ S1 - RL.comp P
      let EY := ContinuousLinearMap.id ℝ H - P.comp RR
      EX = I21.comp (GS.comp J) ∧ EY = J.comp (I21.comp GT) ∧
      IsCompactOperator (EX : S1 → S1) ∧ IsCompactOperator (EY : H → H)
 := by
  intro E I C M G4 d w box closedBox haarBox Hodge b raw a a0
  intro T ν readBox toT H W1 W2 fc mult jet1 jet2 κ
  run_tac liftM (recordBoundary "FULL_TYPE_INPUT_LETS")
  obtain ⟨δ,hδ,hstage⟩ := coefficient_stage κ
  run_tac liftM (recordBoundary "FULL_TYPE_DELTA")
  refine ⟨δ,hδ,?_⟩
  intro U K g Γ Aref φ hU hK hKU hUbox hg hΓ hAref hφ hdata
  intro Aphys cov lower
  run_tac liftM (recordBoundary "FULL_TYPE_PHYSICAL_INPUTS")
  obtain ⟨θ,hθ,hθc,hθs,hθ01,hθ1,A,B,hA,hB,hper,hmatch,hsmall⟩ :=
    hstage U K g Γ Aref φ hU hK hKU hUbox hg hΓ hAref hφ hdata
  run_tac liftM (recordBoundary "FULL_TYPE_COEFFICIENT_STAGE")
  refine ⟨θ,hθ,hθc,hθs,hθ01,hθ1,A,B,hA,hB,?_,hmatch,hsmall,?_,?_,?_⟩
  · intro n x
    exact hper n x
  · exact FourTorusPhysicalChartScalingAndFourier.original_four_torus_physical_box_scaled_fourier_measure.2.1
  · exact FourTorusPhysicalChartScalingAndFourier.original_four_torus_physical_box_scaled_fourier_measure.2.2.2.1
  · refine ⟨graph1,graph2,graph1_closed,graph2_closed,?_,?_,?_⟩
    · intro u
      simpa only [fcRead_apply,frequency] using graph1_mem u
    · intro u
      simpa only [fcRead_apply,frequency] using graph2_mem u
    · run_tac liftM (recordBoundary "FULL_TYPE_GRAPH_VALUES")
      let P := periodicDifferential A (fun j => (hA j).continuous) B hB.continuous
      let Q := periodicFormalAdjoint A hA B hB.continuous
      have hAp : ∀ j n x, A j (x+lattice n) = A j x := fun j n x => (hper n x).1 j
      have hBp : ∀ n x, B (x+lattice n) = B x := fun n x => (hper n x).2
      have hpq : ∀ u v : graph1, inner ℝ (P u) (read0 v) = inner ℝ (read0 u) (Q v) :=
        periodicDifferential_integration_by_parts A hA hAp B hB.continuous
      obtain ⟨_,_,_,_,c,hc,hcoer⟩ := actual_first_order_estimates A hA hsmall B hB.continuous
      run_tac liftM (recordBoundary "FULL_TYPE_COERCIVITY")
      have hmax := actual_maximal_domains A hA hAp hsmall B hB.continuous
      run_tac liftM (recordBoundary "FULL_TYPE_MAXIMAL_DOMAINS")
      obtain ⟨C,hC,hreg⟩ := actual_two_H2_estimates A hA hAp hsmall B hB hBp
      run_tac liftM (recordBoundary "FULL_TYPE_H2")
      refine ⟨read0,lower21,P,Q,read0_injective,(fun _ => rfl),lower21_values,?_,?_,hpq,?_,⟨c,hc,hcoer⟩,hmax,⟨C,hC,hreg⟩,?_,?_⟩
      · exact periodicDifferential_value A (fun j => (hA j).continuous) B hB.continuous
      · exact periodicFormalAdjoint_value A hA B hB.continuous
      · intro f hf hfc hfs
        exact physical_operator_core U hUbox θ (principalCoefficient 1) (fun j x => principalCoefficient (g x) j)
          (lowerCoefficient κ g Γ Aref φ) A (fun j => (hA j).continuous) B hB.continuous hmatch f hf hfc hfs
      · intro R hR
        simpa only [fcRead_apply,modes,fc] using actual_graph_fourier_projections R hR
      · run_tac liftM (recordBoundary "FULL_TYPE_RIESZ_FINAL")
        exact abstract_two_riesz_parametrices P Q read0 read0_injective lower21 lower21_injective
          c hc (fun u => (hcoer u).1) (fun u => (hcoer u).2)
          (fun u f => (hmax u f).1) (fun u f => (hmax u f).2)
          C hC.le (fun u v => (hreg u v).1) (fun u v => (hreg u v).2)
          actual_graph_compact_inclusions.1 actual_graph_compact_inclusions.2




run_cmd recordBoundary "AGY17_SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix
