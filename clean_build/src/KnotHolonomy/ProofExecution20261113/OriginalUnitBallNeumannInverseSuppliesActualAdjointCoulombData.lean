import KnotHolonomy.ProofExecution20261113.OriginalUnitBallNeumannInverseHasActualGeneralW2pEstimate
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeAdjointConnectionPreservesItsActualInnerProduct

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators ENNReal NNReal InnerProductSpace Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallNeumannInverseSuppliesActualAdjointCoulombData

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1094:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_48590571bd71_B1094_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B1094" then
    IO.FS.withFile "B1094_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"


open Function Metric

private abbrev X := S4StereographicMetric.E4
private abbrev B := ball (0 : X) 1
private abbrev S := ↥(sphere (0 : X) 1)
private abbrev μ : Measure X := (volume : Measure X).restrict B
private abbrev σ : Measure S := (volume : Measure X).toSphere
private abbrev F := Lp ℝ 2 μ
private abbrev M := Lp ℝ 2 σ
private abbrev A := PiLp 2 (fun _ : Fin 5 => F)
private abbrev G := WithLp 2 (F × M)
private abbrev V := (μ univ).toReal
private abbrev C₀ := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel
local instance : MeasurableSpace C₀ := borel C₀
local instance : BorelSpace C₀ := ⟨rfl⟩

private abbrev I := Fin (Module.finrank ℝ C₀)
private abbrev basis := stdOrthonormalBasis ℝ C₀
private abbrev coord (a : I) (z : C₀) : ℝ := (basis.repr z) a
private abbrev pack (v : I → ℝ) : C₀ := ∑ a : I, v a • basis a
private def coordL (a : I) : C₀ →L[ℝ] ℝ :=
  (PiLp.proj 2 (fun _ : I => ℝ) a).comp basis.repr.toContinuousLinearEquiv.toContinuousLinearMap

private theorem coordL_apply (a : I) (z : C₀) : coordL a z = coord a z := rfl

private theorem pack_coord (z : C₀) : pack (fun a => coord a z) = z := basis.sum_repr z

private theorem coord_pack (v : I → ℝ) (a : I) : coord a (pack v) = v a := by
  let V : EuclideanSpace ℝ I := WithLp.toLp 2 v
  have h : pack v = basis.repr.symm V := basis.sum_repr_symm V
  rw [h]
  exact congrArg (fun z : EuclideanSpace ℝ I => z a) (basis.repr.apply_symm_apply V)

private theorem coord_injective {z w : C₀} (h : ∀ a, coord a z = coord a w) : z = w :=
  (pack_coord z).symm.trans ((congrArg pack (funext h)).trans (pack_coord w))

private theorem coord_bound (a : I) (z : C₀) : |coord a z| ≤ ‖z‖ := by
  change |basis.repr z a| ≤ ‖z‖
  rw [basis.repr_apply_apply]
  simpa only [basis.norm_eq_one, one_mul] using abs_real_inner_le_norm (basis a) z

private theorem pack_inner (u v : I → ℝ) :
    inner ℝ (pack u) (pack v) = ∑ a : I, u a * v a := by
  refine (basis.sum_inner_mul_inner (pack u) (pack v)).symm.trans (Finset.sum_congr rfl fun a _ => ?_)
  have he (w : I → ℝ) : inner ℝ (basis a) (pack w) = w a :=
    (basis.repr_apply_apply (pack w) a).symm.trans (coord_pack w a)
  rw [real_inner_comm (basis a) (pack u),he u,he v]

private theorem μ_finite : IsFiniteMeasure μ := by
  constructor
  change (volume : Measure X).restrict B univ < ⊤
  rw [Measure.restrict_apply_univ]
  exact (measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall (0:X) 1).measure_lt_top

private theorem coord_mem {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {q : ℝ≥0∞} {f : α → C₀} (hf : MemLp f q ν) (a : I) :
    MemLp (fun x => coord a (f x)) q ν :=
  (coordL a).comp_memLp' hf

private theorem coord_integral {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f : α → C₀} (hf : Integrable f ν) (a : I) :
    (∫ x, coord a (f x) ∂ν) = coord a (∫ x, f x ∂ν) :=
  (coordL a).integral_comp_comm hf

private theorem two_integrable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {ν : Measure α} [IsFiniteMeasure ν] {f : α → E} (hf : MemLp f 2 ν) :
    Integrable f ν := hf.integrable (by norm_num)

private theorem product_integrable {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    {f g : α → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    Integrable (fun x => f x * g x) ν :=
  (hf.fun_mul (r := 1) hg).integrable (by simp)

private theorem pack_mem {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {q : ℝ≥0∞} {g : I → α → ℝ} (h : ∀ a, MemLp (g a) q ν) :
    MemLp (fun x => pack (fun a => g a x)) q ν :=
  memLp_finsetSum Finset.univ (fun a _ =>
    ((1 : ℝ →L[ℝ] ℝ).smulRight (basis a)).comp_memLp' (h a))

private theorem pack_integral {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f : I → α → ℝ} (hf : ∀ a, Integrable (f a) ν) :
    (∫ x, pack (fun a => f a x) ∂ν) = pack (fun a => ∫ x, f a x ∂ν) := by
  unfold pack
  rw [integral_finsetSum Finset.univ (fun a _ => (hf a).smul_const (basis a))]
  exact Finset.sum_congr rfl (fun a _ => integral_smul_const (f a) (basis a))

private theorem pow_two_le {p : ℝ} (hp : 2 < p) : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
  simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hp.le

run_cmd recordBoundary "ORIGINAL_ADJOINT_ORTHONORMAL_COORDINATES_AND_THEIR_BOCHNER_INTEGRALS"


private abbrev ep (p : ℝ) := ENNReal.ofReal p
private abbrev angle (x y : S) := Real.arccos (inner ℝ (x : X) (y : X))
private abbrev SN (p : ℝ) (g : X → ℝ) := (eLpNorm g (ep p) μ).toReal
private abbrev VN (p : ℝ) (g : X → C₀) := (eLpNorm g (ep p) μ).toReal
private abbrev BN (p : ℝ) (g : S → ℝ) :=
  (∫⁻ x : S, ENNReal.ofReal (|g x| ^ p) ∂σ) +
  ∫⁻ q : S × S, ENNReal.ofReal (|g q.2-g q.1| ^ p / angle q.1 q.2 ^ (p+2)) ∂σ.prod σ
private abbrev VB (p : ℝ) (h : S → C₀) :=
  (∫⁻ x : S, ENNReal.ofReal (‖h x‖ ^ p) ∂σ) +
  ∫⁻ q : S × S, ENNReal.ofReal (‖h q.2-h q.1‖ ^ p / angle q.1 q.2 ^ (p+2)) ∂σ.prod σ
private abbrev sdata (h : S → C₀) (a : I) (z : S) := -coord a (h z)
private abbrev fdata (f : X → C₀) (a : I) (x : X) := coord a (f x)
private abbrev compatibility : Set G :=
  {d | (∫ x : X, ((WithLp.ofLp d).1 : F) x ∂μ) =
       (∫ z : S, ((WithLp.ofLp d).2 : M) z ∂σ)}

private theorem fdata_norm {p : ℝ} {f : X → C₀} (hf : MemLp f (ep p) μ) (a : I) :
    SN p (fdata f a) ≤ VN p f := by
  apply ENNReal.toReal_mono hf.eLpNorm_lt_top.ne
  refine eLpNorm_mono (coord_mem hf a).aestronglyMeasurable fun x => ?_
  simpa only [Real.norm_eq_abs] using coord_bound a (f x)

private theorem sdata_bound {p : ℝ} (hp : 0 ≤ p) (h : S → C₀) (a : I) :
    BN p (sdata h a) ≤ VB p h := by
  apply add_le_add
  · apply lintegral_mono
    intro z
    apply ENNReal.ofReal_le_ofReal
    rw [abs_neg]
    exact Real.rpow_le_rpow (abs_nonneg _) (coord_bound a (h z)) hp
  · apply lintegral_mono
    intro q
    apply ENNReal.ofReal_le_ofReal
    apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg (Real.arccos_nonneg _) _)
    have hSub : sdata h a q.2 - sdata h a q.1 = -coord a (h q.2-h q.1) := by
      change -(coordL a (h q.2)) - -(coordL a (h q.1)) = -(coordL a (h q.2-h q.1))
      rw [map_sub]
      ring
    rw [hSub,abs_neg]
    exact Real.rpow_le_rpow (abs_nonneg _) (coord_bound a (h q.2-h q.1)) hp

private theorem sdata_meas {h : S → C₀} (hh : Measurable h) (a : I) :
    Measurable (sdata h a) := ((coordL a).continuous.measurable.comp hh).neg

private theorem make_data {P : Submodule ℝ G} (hP : (P : Set G) = compatibility)
    {f : X → C₀} {h : S → C₀} (hf : MemLp f 2 μ) (hh : MemLp h 2 σ)
    (hBalance : (∫ x, f x ∂μ) + (∫ z, h z ∂σ) = 0) :
    ∃ datum : I → P,
      (∀ a, (((WithLp.ofLp (datum a).val).1 : F) : X → ℝ) =ᵐ[μ] fdata f a) ∧
      (∀ a, (((WithLp.ofLp (datum a).val).2 : M) : S → ℝ) =ᵐ[σ] sdata h a) := by
  let _ : IsFiniteMeasure μ := μ_finite
  let mf (a : I) := coord_mem hf a
  let mh (a : I) : MemLp (sdata h a) 2 σ := (coord_mem hh a).neg
  let pair (a : I) : G := WithLp.toLp 2 ((mf a).toLp (fdata f a), (mh a).toLp (sdata h a))
  have hF (a : I) : (((WithLp.ofLp (pair a)).1 : F) : X → ℝ) =ᵐ[μ] fdata f a :=
    (mf a).coeFn_toLp
  have hH (a : I) : (((WithLp.ofLp (pair a)).2 : M) : S → ℝ) =ᵐ[σ] sdata h a :=
    (mh a).coeFn_toLp
  have hMem (a : I) : pair a ∈ P := by
    change pair a ∈ (P : Set G)
    rw [hP]
    change (∫ x, ((WithLp.ofLp (pair a)).1 : F) x ∂μ) =
      (∫ z, ((WithLp.ofLp (pair a)).2 : M) z ∂σ)
    rw [integral_congr_ae (hF a),integral_congr_ae (hH a)]
    change (∫ x, coord a (f x) ∂μ) = ∫ z, -coord a (h z) ∂σ
    rw [integral_neg,coord_integral (two_integrable hf),coord_integral (two_integrable hh)]
    change coordL a (∫ x, f x ∂μ) = -coordL a (∫ z, h z ∂σ)
    rw [eq_neg_of_add_eq_zero_left hBalance, map_neg]
  exact ⟨fun a => ⟨pair a,hMem a⟩,hF,hH⟩

run_cmd recordBoundary "ACTUAL_SIGNED_SCALAR_DATA_FOR_EACH_COORDINATE_IN_THE_SAME_COMPATIBILITY_SPACE"


private abbrev J {H : Submodule ℝ A} (v : I → H) (k : Fin 5) (x : X) : C₀ :=
  pack fun a => ((v a).val k : F) x
private abbrev T {H : Submodule ℝ A} (trace : H →L[ℝ] M) (v : I → H) (z : S) : C₀ :=
  pack fun a => (trace (v a) : M) z

private abbrev scalarTest {H : Submodule ℝ A} (trace : H →L[ℝ] M) (q : G) (w v : H) : Prop :=
  (∑ i : Fin 4, ∫ x : X, (w.val i.succ : F) x * (v.val i.succ : F) x ∂μ) =
    (∫ z : S, ((WithLp.ofLp q).2 : M) z * (trace v : M) z ∂σ) -
    (∫ x : X, ((WithLp.ofLp q).1 : F) x * (v.val 0 : F) x ∂μ)

private abbrev vectorTest {H : Submodule ℝ A} (trace : H →L[ℝ] M)
    (f : X → C₀) (h : S → C₀) (w v : I → H) : Prop :=
  (∑ i : Fin 4, ∫ x : X, inner ℝ (J w i.succ x) (J v i.succ x) ∂μ) =
    -(∫ z : S, inner ℝ (h z) (T trace v z) ∂σ) -
    (∫ x : X, inner ℝ (f x) (J v 0 x) ∂μ)

private theorem integral_inner_pack {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    {u v : I → α → ℝ} (hu : ∀ a, MemLp (u a) 2 ν) (hv : ∀ a, MemLp (v a) 2 ν) :
    (∫ x, inner ℝ (pack fun a => u a x) (pack fun a => v a x) ∂ν) =
      ∑ a : I, ∫ x, u a x * v a x ∂ν := by
  simp_rw [pack_inner]
  exact integral_finsetSum Finset.univ (fun a _ => product_integrable (hu a) (hv a))

private theorem pair_eq_inner {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (u v : Lp ℝ 2 ν) : (∫ x, u x * v x ∂ν) = inner ℝ u v := by
  rw [L2.inner_def]
  simp only [RCLike.inner_apply',conj_trivial]

private def row {H : Submodule ℝ A} (trace : H →L[ℝ] M) (q : G) (w v : H) : ℝ :=
  (∑ i : Fin 4, inner ℝ (w.val i.succ : F) (v.val i.succ : F)) -
    (inner ℝ ((WithLp.ofLp q).2 : M) (trace v : M) -
      inner ℝ ((WithLp.ofLp q).1 : F) (v.val 0 : F))

private theorem row_zero {H : Submodule ℝ A} (trace : H →L[ℝ] M) (q : G) (w : H) :
    row trace q w 0 = 0 := by
  have h0 (k : Fin 5) : (0 : H).val k = 0 := rfl
  simp only [row,h0,inner_zero_right,map_zero,Finset.sum_const_zero,sub_self]

private theorem scalar_row {H : Submodule ℝ A} (trace : H →L[ℝ] M) (q : G) (w v : H) :
    scalarTest trace q w v ↔ row trace q w v = 0 := by
  unfold scalarTest row
  simp only [pair_eq_inner, sub_eq_zero]

private theorem coordinate_rows {H : Submodule ℝ A} (trace : H →L[ℝ] M)
    {P : Submodule ℝ G} {f : X → C₀} {h : S → C₀} (hf : MemLp f 2 μ) (hh : MemLp h 2 σ)
    {datum : I → P}
    (hF : ∀ a, (((WithLp.ofLp (datum a).val).1 : F) : X → ℝ) =ᵐ[μ] fdata f a)
    (hH : ∀ a, (((WithLp.ofLp (datum a).val).2 : M) : S → ℝ) =ᵐ[σ] sdata h a)
    (w v : I → H) : vectorTest trace f h w v ↔ (∑ a : I, row trace (datum a).val (w a) (v a)) = 0 := by
  let _ : IsFiniteMeasure μ := μ_finite
  have hPair (i : Fin 4) :
      (∫ x : X, inner ℝ (J w i.succ x) (J v i.succ x) ∂μ) =
        ∑ a : I, inner ℝ ((w a).val i.succ : F) ((v a).val i.succ : F) :=
    (integral_inner_pack (fun a => Lp.memLp ((w a).val i.succ : F))
      (fun a => Lp.memLp ((v a).val i.succ : F))).trans
      (Finset.sum_congr rfl fun a _ => pair_eq_inner _ _)
  have hBulk :
      (∫ x : X, inner ℝ (f x) (J v 0 x) ∂μ) =
        ∑ a : I, inner ℝ ((WithLp.ofLp (datum a).val).1 : F) ((v a).val 0 : F) := by
    calc
      _ = ∫ x, inner ℝ (pack fun a => fdata f a x) (J v 0 x) ∂μ :=
        integral_congr_ae (Eventually.of_forall fun x => congrArg (fun z => inner ℝ z (J v 0 x)) (pack_coord (f x)).symm)
      _ = ∑ a : I, ∫ x, fdata f a x * ((v a).val 0 : F) x ∂μ :=
        integral_inner_pack (coord_mem hf) (fun a => Lp.memLp ((v a).val 0 : F))
      _ = _ := Finset.sum_congr rfl fun a _ =>
        (integral_congr_ae ((hF a).symm.mul EventuallyEq.rfl)).trans (pair_eq_inner _ _)
  have hBoundary :
      -(∫ z : S, inner ℝ (h z) (T trace v z) ∂σ) =
        ∑ a : I, inner ℝ ((WithLp.ofLp (datum a).val).2 : M) (trace (v a) : M) := by
    calc
      _ = -(∫ z, inner ℝ (pack fun a => coord a (h z)) (T trace v z) ∂σ) :=
        congrArg Neg.neg (integral_congr_ae (Eventually.of_forall fun z =>
          congrArg (fun y => inner ℝ y (T trace v z)) (pack_coord (h z)).symm))
      _ = -(∑ a : I, ∫ z, coord a (h z) * (trace (v a) : M) z ∂σ) :=
        congrArg Neg.neg (integral_inner_pack (coord_mem hh) (fun a => Lp.memLp (trace (v a) : M)))
      _ = ∑ a : I, ∫ z, sdata h a z * (trace (v a) : M) z ∂σ := by
        rw [← Finset.sum_neg_distrib]
        simp only [sdata,neg_mul,integral_neg]
      _ = _ := Finset.sum_congr rfl fun a _ =>
        (integral_congr_ae ((hH a).symm.mul EventuallyEq.rfl)).trans (pair_eq_inner _ _)
  unfold vectorTest
  simp_rw [hPair,hBulk,hBoundary]
  rw [Finset.sum_comm]
  unfold row
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,sub_eq_zero]

private theorem vector_weak_rows {H : Submodule ℝ A} (trace : H →L[ℝ] M)
    {P : Submodule ℝ G} {f : X → C₀} {h : S → C₀} (hf : MemLp f 2 μ) (hh : MemLp h 2 σ)
    {datum : I → P}
    (hF : ∀ a, (((WithLp.ofLp (datum a).val).1 : F) : X → ℝ) =ᵐ[μ] fdata f a)
    (hH : ∀ a, (((WithLp.ofLp (datum a).val).2 : M) : S → ℝ) =ᵐ[σ] sdata h a)
    (w : I → H) :
    (∀ v : I → H, vectorTest trace f h w v) ↔
      (∀ (a : I) (v : H), scalarTest trace (datum a).val (w a) v) := by
  classical
  constructor
  · intro hw a v
    let z : I → H := Pi.single a v
    have h := (coordinate_rows trace hf hh hF hH w z).1 (hw z)
    have hz : (∑ j : I, row trace (datum j).val (w j) (z j)) =
        row trace (datum a).val (w a) v := by
      rw [Finset.sum_eq_single a]
      · simp [z]
      · intro j _ hja
        have hj : z j = 0 := by simp [z,hja]
        rw [hj,row_zero]
      · simp
    exact (scalar_row trace _ _ _).2 (hz.symm.trans h)
  · intro hw v
    apply (coordinate_rows trace hf hh hF hH w v).2
    exact Finset.sum_eq_zero fun a _ => (scalar_row trace _ _ _).1 (hw a (v a))

private theorem packed_mean_zero {H : Submodule ℝ A} {avg : H →L[ℝ] ℝ}
    (hV : 0 < V) (hAvg : ∀ u : H, avg u = (∫ x : X, (u.val 0 : F) x ∂μ) / V)
    {u : I → H} (hu : ∀ a, avg (u a) = 0) :
    (∫ x : X, J u 0 x ∂μ) = 0 := by
  let _ : IsFiniteMeasure μ := μ_finite
  rw [pack_integral (fun a => two_integrable (Lp.memLp ((u a).val 0 : F)))]
  have hZero (a : I) : (∫ x : X, ((u a).val 0 : F) x ∂μ) = 0 := by
    have he := (hAvg (u a)).symm.trans (hu a)
    exact (div_eq_zero_iff.1 he).resolve_right hV.ne'
  simp only [pack,hZero,zero_smul,Finset.sum_const_zero]

run_cmd recordBoundary "EQUIVALENT_EXACT_VECTOR_GREEN_TESTS_AND_MEAN_ZERO_ON_THE_SAME_INVERSE"


private abbrev JP (p : ℝ) := Lp ℝ (ep p) μ
private abbrev d (ψ : X → ℝ) (j : Fin 4) (x : X) :=
  fderiv ℝ ψ x (S4StereographicMetric.basis j)

private theorem pack_norm {p : ℝ} (hp : 2 < p) {v : I → X → ℝ}
    (hv : ∀ a, MemLp (v a) (ep p) μ) :
    VN p (fun x => pack (fun a => v a x)) ≤ ∑ a : I, SN p (v a) := by
  let w (a : I) (x : X) := v a x • basis a
  have hw (a : I) : MemLp (w a) (ep p) μ :=
    ((1 : ℝ →L[ℝ] ℝ).smulRight (basis a)).comp_memLp' (hv a)
  have hN (a : I) : eLpNorm (w a) (ep p) μ = eLpNorm (v a) (ep p) μ :=
    eLpNorm_congr_norm_ae (hw a).aestronglyMeasurable (hv a).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        change ‖v a x • basis a‖ = ‖v a x‖
        rw [norm_smul,basis.norm_eq_one,mul_one])
  have hp₁ : (1 : ℝ≥0∞) ≤ ep p := (by norm_num : (1 : ℝ≥0∞) ≤ 2).trans (pow_two_le hp)
  have hFin : (∑ a : I, eLpNorm (w a) (ep p) μ) ≠ ⊤ :=
    ENNReal.sum_ne_top.2 (fun a _ => (hw a).eLpNorm_lt_top.ne)
  have he : (fun x => pack (fun a => v a x)) = ∑ a : I, w a := by
    ext x
    simp only [pack,w,Finset.sum_apply]
  rw [show VN p (fun x => pack (fun a => v a x)) = (eLpNorm (∑ a : I, w a) (ep p) μ).toReal by rw [he]]
  calc
    _ ≤ (∑ a : I, eLpNorm (w a) (ep p) μ).toReal :=
      ENNReal.toReal_mono hFin (eLpNorm_sum_le hp₁)
    _ = _ := by rw [ENNReal.toReal_sum (fun a _ => (hw a).eLpNorm_lt_top.ne)]; simp_rw [hN]

private theorem scalar_test_pairing {p : ℝ} (hp : 2 < p) {v : I → JP p} {ψ : X → ℝ}
    (hψ : MemLp ψ 2 μ) :
    (∫ x : X, ψ x • pack (fun a => v a x) ∂μ) =
      pack (fun a => ∫ x : X, v a x * ψ x ∂μ) := by
  let _ : IsFiniteMeasure μ := μ_finite
  have hv (a : I) : MemLp (v a : X → ℝ) 2 μ := (Lp.memLp (v a)).mono_exponent (pow_two_le hp)
  calc
    _ = ∫ x : X, pack (fun a => v a x * ψ x) ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        simp only [pack,Finset.smul_sum,smul_smul,mul_comm (ψ x)]
    _ = _ := pack_integral (fun a => product_integrable (hv a) hψ)

private abbrev ScalarRough {H : Submodule ℝ A} {avg : H →L[ℝ] ℝ} {P : Submodule ℝ G}
    (inv : P →L[ℝ] LinearMap.ker avg.toLinearMap) (p K : ℝ) : Prop :=
  ∀ (data : P) (h : S → ℝ),
    let f : X → ℝ := (WithLp.ofLp data.val).1;
    MemLp f (ep p) μ → Measurable h → BN p h < ⊤ →
    (((WithLp.ofLp data.val).2 : M) : S → ℝ) =ᵐ[σ] h →
    let u := (inv data).val;
    ∃ (U₀ : JP p) (U₁ : Fin 4 → JP p) (U₂ : Fin 4 → Fin 4 → JP p),
      (fun x => U₀ x) =ᵐ[μ] ((u.val 0 : F) : X → ℝ) ∧
      (∀ i : Fin 4, (fun x => U₁ i x) =ᵐ[μ] ((u.val i.succ : F) : X → ℝ)) ∧
      (∀ i j : Fin 4, ∀ ψ : X → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
        (∫ x, U₂ i j x * ψ x ∂μ) = -(∫ x, U₁ i x * d ψ j x ∂μ)) ∧
      (∀ᵐ x ∂μ, (∑ i : Fin 4, U₂ i i x) = f x) ∧
      SN p (fun x => U₀ x) + (∑ i : Fin 4, SN p (fun x => U₁ i x)) +
        (∑ i : Fin 4, ∑ j : Fin 4, SN p (fun x => U₂ i j x)) ≤
          K*(SN p f + (BN p h).toReal ^ (1/p))

private theorem jets_estimate {p K : ℝ} (hp : 2 < p) {f : X → C₀} {h : S → C₀}
    (v₀ : I → JP p) (v₁ : I → Fin 4 → JP p) (v₂ : I → Fin 4 → Fin 4 → JP p)
    (hC : ∀ a : I, SN p (v₀ a) + (∑ i : Fin 4, SN p (v₁ a i)) +
      (∑ i : Fin 4, ∑ j : Fin 4, SN p (v₂ a i j)) ≤ K*(VN p f + (VB p h).toReal ^ (1/p))) :
    VN p (fun x => pack (fun a => v₀ a x)) +
      (∑ i : Fin 4, VN p (fun x => pack (fun a => v₁ a i x))) +
      (∑ i : Fin 4, ∑ j : Fin 4, VN p (fun x => pack (fun a => v₂ a i j x))) ≤
        (Module.finrank ℝ C₀ : ℝ)*K*(VN p f + (VB p h).toReal ^ (1/p)) := by
  have h0 := pack_norm hp (fun a => Lp.memLp (v₀ a))
  have h1 (i : Fin 4) := pack_norm hp (fun a => Lp.memLp (v₁ a i))
  have h2 (i j : Fin 4) := pack_norm hp (fun a => Lp.memLp (v₂ a i j))
  have hSwap₁ : (∑ i : Fin 4, ∑ a : I, SN p (v₁ a i)) =
      ∑ a : I, ∑ i : Fin 4, SN p (v₁ a i) := Finset.sum_comm
  have hSwap₂ : (∑ i : Fin 4, ∑ j : Fin 4, ∑ a : I, SN p (v₂ a i j)) =
      ∑ a : I, ∑ i : Fin 4, ∑ j : Fin 4, SN p (v₂ a i j) := by
    calc
      _ = ∑ ij : Fin 4 × Fin 4, ∑ a : I, SN p (v₂ a ij.1 ij.2) := (Fintype.sum_prod_type _).symm
      _ = ∑ a : I, ∑ ij : Fin 4 × Fin 4, SN p (v₂ a ij.1 ij.2) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _
  calc
    _ ≤ (∑ a : I, SN p (v₀ a)) + (∑ i : Fin 4, ∑ a : I, SN p (v₁ a i)) +
        (∑ i : Fin 4, ∑ j : Fin 4, ∑ a : I, SN p (v₂ a i j)) :=
      add_le_add (add_le_add h0 (Finset.sum_le_sum fun i _ => h1 i))
        (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h2 i j)
    _ = ∑ a : I, (SN p (v₀ a) + (∑ i : Fin 4, SN p (v₁ a i)) +
        ∑ i : Fin 4, ∑ j : Fin 4, SN p (v₂ a i j)) := by
      rw [hSwap₁,hSwap₂,Finset.sum_add_distrib,Finset.sum_add_distrib]
    _ ≤ ∑ _a : I, K*(VN p f + (VB p h).toReal ^ (1/p)) :=
      Finset.sum_le_sum fun a _ => hC a
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

private theorem vector_jets {p K : ℝ} (hp : 2 < p) (hK : 0 < K)
    {H : Submodule ℝ A} {avg : H →L[ℝ] ℝ} {P : Submodule ℝ G}
    {inv : P →L[ℝ] LinearMap.ker avg.toLinearMap} (hRough : ScalarRough inv p K)
    {f : X → C₀} {h : S → C₀} (hf : MemLp f (ep p) μ) (hh : Measurable h) (hB : VB p h < ⊤)
    {datum : I → P}
    (hF : ∀ a, (((WithLp.ofLp (datum a).val).1 : F) : X → ℝ) =ᵐ[μ] fdata f a)
    (hH : ∀ a, (((WithLp.ofLp (datum a).val).2 : M) : S → ℝ) =ᵐ[σ] sdata h a) :
    let u := fun a => (inv (datum a)).val;
    ∃ (U₀ : X → C₀) (U₁ : Fin 4 → X → C₀) (U₂ : Fin 4 → Fin 4 → X → C₀),
      U₀ =ᵐ[μ] J u 0 ∧ (∀ i : Fin 4, U₁ i =ᵐ[μ] J u i.succ) ∧
      MemLp U₀ (ep p) μ ∧ (∀ i, MemLp (U₁ i) (ep p) μ) ∧
      (∀ i j, MemLp (U₂ i j) (ep p) μ) ∧
      (∀ i j, ∀ ψ : X → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
        (∫ x, ψ x • U₂ i j x ∂μ) = -(∫ x, d ψ j x • U₁ i x ∂μ)) ∧
      (∀ᵐ x ∂μ, (∑ i : Fin 4, U₂ i i x) = f x) ∧
      VN p U₀ + (∑ i : Fin 4, VN p (U₁ i)) + (∑ i : Fin 4, ∑ j : Fin 4, VN p (U₂ i j)) ≤
        (Module.finrank ℝ C₀ : ℝ)*K*(VN p f + (VB p h).toReal ^ (1/p)) := by
  intro u
  classical
  have hp0 : 0 < p := by linarith
  have hEach (a : I) :
      ∃ (v₀ : JP p) (v₁ : Fin 4 → JP p) (v₂ : Fin 4 → Fin 4 → JP p),
        (v₀ : X → ℝ) =ᵐ[μ] ((u a).val 0 : F) ∧
        (∀ i : Fin 4, (v₁ i : X → ℝ) =ᵐ[μ] ((u a).val i.succ : F)) ∧
        (∀ i j : Fin 4, ∀ ψ : X → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
          (∫ x, v₂ i j x * ψ x ∂μ) = -(∫ x, v₁ i x * d ψ j x ∂μ)) ∧
        (∀ᵐ x ∂μ, (∑ i : Fin 4, v₂ i i x) = fdata f a x) ∧
        SN p v₀ + (∑ i : Fin 4, SN p (v₁ i)) + (∑ i : Fin 4, ∑ j : Fin 4, SN p (v₂ i j)) ≤
          K*(VN p f + (VB p h).toReal ^ (1/p)) := by
    have hSub : BN p (sdata h a) ≤ VB p h := sdata_bound hp0.le h a
    have hm : MemLp (((WithLp.ofLp (datum a).val).1 : F) : X → ℝ) (ep p) μ :=
      (memLp_congr_ae (hF a)).2 (coord_mem hf a)
    obtain ⟨v₀,v₁,v₂,h₀,h₁,hw,ht,hN⟩ := hRough (datum a) (sdata h a)
      hm (sdata_meas hh a) (hSub.trans_lt hB) (hH a)
    have hS := Real.rpow_le_rpow ENNReal.toReal_nonneg (ENNReal.toReal_mono hB.ne hSub)
      (one_div_nonneg.mpr hp0.le)
    have hR : SN p (((WithLp.ofLp (datum a).val).1 : F) : X → ℝ) ≤ VN p f := by
      rw [SN,eLpNorm_congr_ae (hF a)]
      exact fdata_norm hf a
    exact ⟨v₀,v₁,v₂,h₀,h₁,hw,Filter.EventuallyEq.trans ht (hF a),
      hN.trans (mul_le_mul_of_nonneg_left (add_le_add hR hS) hK.le)⟩
  choose v₀ v₁ v₂ hv using hEach
  let U₀ (x : X) := pack fun a => v₀ a x
  let U₁ (i : Fin 4) (x : X) := pack fun a => v₁ a i x
  let U₂ (i j : Fin 4) (x : X) := pack fun a => v₂ a i j x
  refine ⟨U₀,U₁,U₂,?_,?_,pack_mem (fun a => Lp.memLp (v₀ a)),
    (fun i => pack_mem (fun a => Lp.memLp (v₁ a i))),
    (fun i j => pack_mem (fun a => Lp.memLp (v₂ a i j))),?_,?_,?_⟩
  · filter_upwards [ae_all_iff.2 (fun a => (hv a).1)] with x hx
    exact congrArg pack (funext hx)
  · intro i
    filter_upwards [ae_all_iff.2 (fun a => (hv a).2.1 i)] with x hx
    exact congrArg pack (funext hx)
  · intro i j ψ hψ hκ hSupp
    have hM : MemLp ψ 2 μ := hψ.continuous.memLp_of_hasCompactSupport hκ
    have hD : MemLp (d ψ j) 2 μ :=
      (((contDiff_infty_iff_fderiv.mp hψ).2).clm_apply contDiff_const).continuous.memLp_of_hasCompactSupport
        (hκ.fderiv_apply ℝ (S4StereographicMetric.basis j))
    rw [scalar_test_pairing hp hM,scalar_test_pairing hp hD]
    apply coord_injective
    intro a
    have he := (hv a).2.2.1 i j ψ hψ hκ hSupp
    change coordL a (pack _) = coordL a (-pack _)
    rw [map_neg]
    simpa only [coordL_apply,coord_pack] using he
  · filter_upwards [ae_all_iff.2 (fun a => (hv a).2.2.2.1)] with x hx
    apply coord_injective
    intro a
    change coordL a (∑ i : Fin 4, pack (fun b => v₂ b i i x)) = coord a (f x)
    rw [map_sum]
    simpa only [coordL_apply,coord_pack] using hx a
  · exact jets_estimate hp v₀ v₁ v₂ (fun a => (hv a).2.2.2.2)

run_cmd recordBoundary "VECTOR_WEAK_HESSIAN_POISSON_AND_THE_ACTUAL_FINRANK_TIMES_SCALAR_BOUND"


set_option linter.unusedTactic false in
theorem same_unit_ball_neumann_inverse_solves_original_adjoint_coulomb_data :
let E4 := S4StereographicMetric.E4;
  let B := Metric.ball (0 : E4) 1;
  let S := ↥(Metric.sphere (0 : E4) 1);
  let μ := (volume : Measure E4).restrict B;
  let σ : Measure S := (volume : Measure E4).toSphere;
  let F := Lp ℝ 2 μ;
  let M := Lp ℝ 2 σ;
  let A := PiLp 2 (fun _ : Fin 5 => F);
  let G := WithLp 2 (F × M);
  let V := (μ Set.univ).toReal;
  let b := S4StereographicMetric.basis;
  let d := fun (f : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ f x (b i);
  let Smooth : Set A := {a | ∃ f : E4 → ℝ, ContDiff ℝ ∞ f ∧
    ((a 0 : F) : E4 → ℝ) =ᵐ[μ] f ∧
    ∀ i : Fin 4, ((a i.succ : F) : E4 → ℝ) =ᵐ[μ] d f i};
  let Weak : Set A := {a | ∀ φ : E4 → ℝ,
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
    ∀ i : Fin 4, (∫ x : E4, (a i.succ : F) x * φ x ∂μ) =
      -(∫ x : E4, (a 0 : F) x * d φ i x ∂μ)};
  let C := Metric.closedBall (0 : E4) 1;
  let dc := fun (u : E4 → ℝ) (i : Fin 4) (x : E4) => fderivWithin ℝ u C x (b i);
  let lapC := fun (u : E4 → ℝ) (x : E4) =>
    ∑ i : Fin 4, fderivWithin ℝ (dc u i) C x (b i);
  let normalC := fun (u : E4 → ℝ) (θ : S) =>
    fderivWithin ℝ u C (θ : E4) (θ : E4);
  let normal := fun (u : E4 → ℝ) (θ : S) => fderiv ℝ u (θ : E4) (θ : E4);
  let lap := fun (u : E4 → ℝ) (x : E4) => ∑ i : Fin 4, fderiv ℝ (d u i) x (b i);
  0 < V ∧
  ∃ (H : Submodule ℝ A) (avg : H →L[ℝ] ℝ) (constant : ℝ →L[ℝ] H) (trace : H →L[ℝ] M),
    (H : Set A) = Weak ∧ (H : Set A) = closure Smooth ∧ IsClosed (H : Set A) ∧
    (∀ u v : H, (u.val 0 : F) = v.val 0 → u = v) ∧
    (∀ u : H, avg u = (∫ x : E4, (u.val 0 : F) x ∂μ) / V) ∧
    (∀ (t : ℝ), avg (constant t) = t ∧
      (((constant t).val 0 : F) : E4 → ℝ) =ᵐ[μ] (fun _ => t) ∧
      ((trace (constant t) : M) : S → ℝ) =ᵐ[σ] (fun _ => t) ∧
      (∀ i : Fin 4, (constant t).val i.succ = 0)) ∧
    (∀ u : H, ‖trace u‖ ^ 2 ≤ 32 * ‖u‖ ^ 2) ∧
    (∀ u : H, avg u = 0 → ‖u‖ ^ 2 ≤ 65 * ∑ i : Fin 4, ‖u.val i.succ‖ ^ 2) ∧
    (∀ (v : H) (f : E4 → ℝ), ContDiff ℝ ∞ f →
      ((v.val 0 : F) : E4 → ℝ) =ᵐ[μ] f →
      (∀ i : Fin 4, ((v.val i.succ : F) : E4 → ℝ) =ᵐ[μ] d f i) →
      ((trace v : M) : S → ℝ) =ᵐ[σ] (fun θ : S => f (θ : E4))) ∧
    let test := fun (d : G) (u v : H) =>
      (∑ i : Fin 4, ∫ x : E4, (u.val i.succ : F) x * (v.val i.succ : F) x ∂μ) =
        (∫ θ : S, ((WithLp.ofLp d).2 : M) θ * (trace v : M) θ ∂σ) -
          (∫ x : E4, ((WithLp.ofLp d).1 : F) x * (v.val 0 : F) x ∂μ);
    ∃ P : Submodule ℝ G,
      (P : Set G) = {d | (∫ x : E4, ((WithLp.ofLp d).1 : F) x ∂μ) =
                        (∫ θ : S, ((WithLp.ofLp d).2 : M) θ ∂σ)} ∧
      IsClosed (P : Set G) ∧
      ∃ inverse : P →L[ℝ] LinearMap.ker avg.toLinearMap,
        (∀ d : P,
          let u : H := (inverse d).val;
          avg u = 0 ∧
          ‖u‖ ≤ (65 * (1 + Real.sqrt 32)) * ‖d‖ ∧
          (∀ v : H, test d.val u v) ∧
          (∀ u' : H, avg u' = 0 → (∀ v : H, test d.val u' v) → u' = u)) ∧
        (∀ (u : E4 → ℝ) (a : H), ContDiff ℝ ∞ u → avg a = 0 →
          ((a.val 0 : F) : E4 → ℝ) =ᵐ[μ] u →
          (∀ i : Fin 4, ((a.val i.succ : F) : E4 → ℝ) =ᵐ[μ] d u i) →
          ∃ d₀ : P,
            (((WithLp.ofLp d₀.val).1 : F) : E4 → ℝ) =ᵐ[μ] lap u ∧
            (((WithLp.ofLp d₀.val).2 : M) : S → ℝ) =ᵐ[σ] normal u ∧
            (inverse d₀).val = a) ∧
        ∀ p : ℝ, 2 < p →
          let ep := ENNReal.ofReal p;
          let dS := fun (x y : S) => Real.arccos (inner ℝ (x : E4) (y : E4));
          let surf := fun h : E4 → ℝ =>
            (∫⁻ x : S, ENNReal.ofReal (|h (x : E4)| ^ p) ∂σ) +
            ∫⁻ q : S × S, ENNReal.ofReal (|h (q.2 : E4) - h (q.1 : E4)| ^ p /
              (dS q.1 q.2) ^ (p + 2)) ∂(σ.prod σ);
          let N := fun f : E4 → ℝ => (eLpNorm f ep μ).toReal;
          let W₂ := fun f : E4 → ℝ => N f + (∑ i : Fin 4, N (dc f i)) +
            ∑ i : Fin 4, ∑ j : Fin 4, N (dc (dc f i) j);
          ∃ Aₚ > (0 : ℝ),
            (∀ (d₀ : P) (fSmooth hSmooth : E4 → ℝ),
              ContDiff ℝ ∞ fSmooth → ContDiff ℝ ∞ hSmooth →
              surf hSmooth < ⊤ →
              (((WithLp.ofLp d₀.val).1 : F) : E4 → ℝ) =ᵐ[μ] fSmooth →
              (((WithLp.ofLp d₀.val).2 : M) : S → ℝ) =ᵐ[σ]
                (fun θ : S => hSmooth (θ : E4)) →
              let u : H := (inverse d₀).val;
              ∃ (uSmooth : E4 → ℝ) (approximants : ℕ → E4 → ℝ),
                ContDiffOn ℝ ∞ uSmooth C ∧
                ((u.val 0 : F) : E4 → ℝ) =ᵐ[μ] uSmooth ∧
                (∀ i : Fin 4, ((u.val i.succ : F) : E4 → ℝ) =ᵐ[μ] dc uSmooth i) ∧
                EqOn (lapC uSmooth) fSmooth C ∧
                (∀ θ : S, normalC uSmooth θ = hSmooth (θ : E4)) ∧
                ((trace u : M) : S → ℝ) =ᵐ[σ] (fun θ : S => uSmooth (θ : E4)) ∧
                (∫ x : E4, uSmooth x ∂μ) = 0 ∧
                (∀ n, ContDiff ℝ ∞ (approximants n) ∧ HasCompactSupport (approximants n)) ∧
                TendstoUniformlyOn approximants uSmooth atTop C ∧
                (∀ i : Fin 4, TendstoUniformlyOn (fun n => d (approximants n) i) (dc uSmooth i) atTop C) ∧
                TendstoUniformlyOn (fun n => lap (approximants n)) (lapC uSmooth) atTop C ∧
                MemLp uSmooth ep μ ∧ (∀ i : Fin 4, MemLp (dc uSmooth i) ep μ) ∧
                (∀ i j : Fin 4, MemLp (dc (dc uSmooth i) j) ep μ) ∧
                W₂ uSmooth ≤ Aₚ * (N fSmooth + (surf hSmooth).toReal ^ (1 / p))) ∧
            let BN := fun h : S → ℝ =>
              (∫⁻ x : S, ENNReal.ofReal (|h x| ^ p) ∂σ) +
              ∫⁻ q : S × S, ENNReal.ofReal (|h q.2 - h q.1| ^ p /
                (dS q.1 q.2) ^ (p + 2)) ∂(σ.prod σ);
            let Jp := Lp ℝ ep μ;
            (∀ (data : P) (h : S → ℝ),
              let f : E4 → ℝ := (WithLp.ofLp data.val).1;
              MemLp f ep μ → Measurable h → BN h < ⊤ →
              (((WithLp.ofLp data.val).2 : M) : S → ℝ) =ᵐ[σ] h →
              let u : H := (inverse data).val;
              ∃ (U₀ : Jp) (U₁ : Fin 4 → Jp) (U₂ : Fin 4 → Fin 4 → Jp),
                (fun x : E4 => U₀ x) =ᵐ[μ] ((u.val 0 : F) : E4 → ℝ) ∧
                (∀ i : Fin 4, (fun x : E4 => U₁ i x) =ᵐ[μ] ((u.val i.succ : F) : E4 → ℝ)) ∧
                (∀ i j : Fin 4, ∀ ψ : E4 → ℝ,
                  ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
                  (∫ x : E4, U₂ i j x * ψ x ∂μ) = -(∫ x : E4, U₁ i x * d ψ j x ∂μ)) ∧
                (∀ᵐ x : E4 ∂μ, (∑ i : Fin 4, U₂ i i x) = f x) ∧
                N (fun x : E4 => U₀ x) + (∑ i : Fin 4, N (fun x : E4 => U₁ i x)) +
                  (∑ i : Fin 4, ∑ j : Fin 4, N (fun x : E4 => U₂ i j x)) ≤
                    Aₚ * (N f + (BN h).toReal ^ (1 / p))) ∧
            let C₀ := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel;
            letI : MeasurableSpace C₀ := borel C₀;
            letI : BorelSpace C₀ := ⟨rfl⟩;
            let I := Fin (Module.finrank ℝ C₀);
            let basis := stdOrthonormalBasis ℝ C₀;
            let coord := fun (a : I) (z : C₀) => (basis.repr z) a;
            let sumCoord := fun (v : I → ℝ) => ∑ a : I, v a • basis a;
            let VNorm := fun (f : E4 → C₀) => (eLpNorm f ep μ).toReal;
            let VB := fun h : S → C₀ =>
              (∫⁻ x : S, ENNReal.ofReal (‖h x‖ ^ p) ∂σ) +
              ∫⁻ q : S × S, ENNReal.ofReal (‖h q.2 - h q.1‖ ^ p /
                (dS q.1 q.2) ^ (p + 2)) ∂(σ.prod σ);
            ∃ lift : (I → P) →L[ℝ] (I → LinearMap.ker avg.toLinearMap),
              (∀ (datum : I → P) (a : I), lift datum a = inverse (datum a)) ∧
              ∀ (f : E4 → C₀) (h : S → C₀),
                MemLp f 2 μ → MemLp f ep μ → Measurable h → MemLp h 2 σ → VB h < ⊤ →
                (∫ x : E4, f x ∂μ) + (∫ θ : S, h θ ∂σ) = 0 →
                ∃ datum : I → P,
                  (∀ a : I, (((WithLp.ofLp (datum a).val).1 : F) : E4 → ℝ) =ᵐ[μ]
                    (fun x => coord a (f x))) ∧
                  (∀ a : I, (((WithLp.ofLp (datum a).val).2 : M) : S → ℝ) =ᵐ[σ]
                    (fun θ => -(coord a (h θ)))) ∧
                  let u := fun a : I => (lift datum a).val;
                  let J := fun (v : I → H) (k : Fin 5) (x : E4) =>
                    sumCoord (fun a => ((v a).val k : F) x);
                  let T := fun (v : I → H) (θ : S) => sumCoord (fun a => (trace (v a) : M) θ);
                  let testV := fun (w v : I → H) =>
                    (∑ i : Fin 4, ∫ x : E4, inner ℝ (J w i.succ x) (J v i.succ x) ∂μ) =
                      -(∫ θ : S, inner ℝ (h θ) (T v θ) ∂σ) -
                      (∫ x : E4, inner ℝ (f x) (J v 0 x) ∂μ);
                  (∀ a, avg (u a) = 0) ∧ (∫ x : E4, J u 0 x ∂μ) = 0 ∧
                  (∀ v : I → H, testV u v) ∧
                  (∀ w : I → H, (∀ a, avg (w a) = 0) → (∀ v : I → H, testV w v) → w = u) ∧
                  ∃ (U₀ : E4 → C₀) (U₁ : Fin 4 → E4 → C₀) (U₂ : Fin 4 → Fin 4 → E4 → C₀),
                    U₀ =ᵐ[μ] J u 0 ∧
                    (∀ i : Fin 4, U₁ i =ᵐ[μ] J u i.succ) ∧
                    MemLp U₀ ep μ ∧ (∀ i, MemLp (U₁ i) ep μ) ∧
                    (∀ i j, MemLp (U₂ i j) ep μ) ∧
                    (∀ i j, ∀ ψ : E4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
                      tsupport ψ ⊆ B →
                      (∫ x : E4, ψ x • U₂ i j x ∂μ) = -(∫ x : E4, d ψ j x • U₁ i x ∂μ)) ∧
                    (∀ᵐ x : E4 ∂μ, (∑ i : Fin 4, U₂ i i x) = f x) ∧
                    VNorm U₀ + (∑ i : Fin 4, VNorm (U₁ i)) +
                      (∑ i : Fin 4, ∑ j : Fin 4, VNorm (U₂ i j)) ≤
                        (Module.finrank ℝ C₀ : ℝ) * Aₚ *
                          (VNorm f + (VB h).toReal ^ (1 / p)) := by
  intro E4 B S μ σ F M A G V b d Smooth Weak C dc lapC normalC normal lap
  obtain ⟨hVol,H,avg,constant,trace,hWeak,hSmooth,hClosed,hFaithful,hAvg,hConst,hTrace,
    hCoercive,hTraceRead,P,hCompatible,hPClosed,inverse,hWeakSolve,hSmoothSolve,hEstimate⟩ :=
    OriginalUnitBallNeumannInverseHasActualGeneralW2pEstimate.the_same_mean_zero_inverse_has_the_general_actual_W2p_and_Besov_estimate
  refine ⟨hVol,H,avg,constant,trace,hWeak,hSmooth,hClosed,hFaithful,hAvg,hConst,hTrace,
    hCoercive,hTraceRead,P,hCompatible,hPClosed,inverse,hWeakSolve,hSmoothSolve,?_⟩
  intro p hp ep angle surf N W₂
  obtain ⟨K,hK,hSmoothEstimate,hRough⟩ := hEstimate p hp
  refine ⟨K,hK,hSmoothEstimate,?_⟩
  intro BN JP
  refine ⟨hRough,?_⟩
  intro C₀ I basis coord sumCoord VNorm VB
  let lift : (I → P) →L[ℝ] (I → LinearMap.ker avg.toLinearMap) :=
    ContinuousLinearMap.pi (fun a => inverse.comp (ContinuousLinearMap.proj a))
  refine ⟨lift,(fun _ _ => rfl),?_⟩
  intro f h hf₂ hfₚ hh hH₂ hB hBalance
  obtain ⟨datum,hDatumF,hDatumH⟩ := make_data hCompatible hf₂ hH₂ hBalance
  refine ⟨datum,hDatumF,hDatumH,?_⟩
  intro u jRead tRead testV
  have hMean (a : I) : avg (u a) = 0 := (hWeakSolve (datum a)).1
  refine ⟨hMean,packed_mean_zero hVol hAvg hMean,?_,?_,?_⟩
  · exact (vector_weak_rows trace hf₂ hH₂ hDatumF hDatumH u).2
      (fun a => (hWeakSolve (datum a)).2.2.1)
  · intro w hw hTest
    have hRows := (vector_weak_rows trace hf₂ hH₂ hDatumF hDatumH w).1 hTest
    exact funext fun a => (hWeakSolve (datum a)).2.2.2 (w a) (hw a) (hRows a)
  · exact vector_jets hp hK hRough hfₚ hh hB hDatumF hDatumH


run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallNeumannInverseSuppliesActualAdjointCoulombData
