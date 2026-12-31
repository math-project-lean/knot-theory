import KnotHolonomy.ProofExecution20261113.OriginalNativeUnitaryFrameNormalizesItsOwnDeterminant
import KnotHolonomy.ProofExecution20261113.S4SameOutwardCurvatureDensityHasItsActualLocalChernSimonsPrimitive

noncomputable section
open Set Manifold Bundle KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped BigOperators Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeFramesHaveTheirExactConnectionTransition

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B804:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_54f8ccc1209d_B804_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B804" then
    IO.FS.withFile "B804_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

open ASDSectors Filter
open scoped _root_.Topology

private abbrev S4 := S4StereographicMetric.S4
private abbrev FiberModel := ASDSectors.SU2Model
private abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
private abbrev Frame (E : NativeSU2Bundle.{u} S4) := Fin 2 → (p : S4) → E.Fiber p

private abbrev SmoothSection (E : NativeSU2Bundle.{u} S4)
    (U : Set S4) (s : (p : S4) → E.Fiber p) :=
  ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, FiberModel)) ∞
    (fun p => TotalSpace.mk' FiberModel p (s p)) U

private abbrev SmoothFrame (E : NativeSU2Bundle.{u} S4) (U : Set S4) (s : Frame E) :=
  ∀ i, SmoothSection E U (s i)

private abbrev SmoothMatrix (U : Set S4) (M : S4 → Mat) :=
  ∀ i j : Fin 2, ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun p => M p i j) U

private abbrev UnitaryFrame (E : NativeSU2Bundle.{u} S4) (U : Set S4) (s : Frame E) :=
  ∀ p ∈ U, Orthonormal ℂ (fun i => s i p) ∧
    E.determinant p (fun i => s i p) = 1 ∧
    ∀ z : E.Fiber p, (∑ i : Fin 2, inner ℂ (s i p) z • s i p) = z

private abbrev ComplexLeibniz (E : NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) FiberModel E.Fiber) :=
  ∀ (f : S4 → ℂ) (s : (q : S4) → E.Fiber q),
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, FiberModel)) ∞ (fun q => TotalSpace.mk' FiberModel q (s q)) →
    ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
      A (fun q => f q • s q) p v = f p • A s p v + mvfderiv (𝓡 4) f p v • s p

private abbrev readFrame {E : NativeSU2Bundle.{u} S4} (t s : Frame E) (p : S4) : Mat :=
  Matrix.of (fun i j => inner ℂ (t i p) (s j p))

private abbrev Γ {E : NativeSU2Bundle.{u} S4} (A : CovariantDerivative (𝓡 4) FiberModel E.Fiber)
    (s : Frame E) (p : S4) (v : TangentSpace (𝓡 4) p) : Mat :=
  Matrix.of (fun i j => inner ℂ (s i p) (A (s j) p v))

private abbrev deriv (g : S4 → Mat) (p : S4) (v : TangentSpace (𝓡 4) p) : Mat :=
  Matrix.of (fun i j => mvfderiv (𝓡 4) (fun q => g q i j) p v)

private abbrev chartFrame (E : NativeSU2Bundle.{u} S4) (a : S4) : Frame E :=
  fun i p => (S4LocalTwistedCharts.fundamentalChart E a).symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ i)

private abbrev chartRead (E : NativeSU2Bundle.{u} S4) (a : S4) (s : Frame E) (p : S4) : Mat :=
  Matrix.of (fun i j => ((S4LocalTwistedCharts.fundamentalChart E a).continuousLinearMapAt ℂ p (s j p)) i)

private theorem smooth_pair (E : NativeSU2Bundle.{u} S4) (U : Set S4) (hU : IsOpen U)
    (s t : (p : S4) → E.Fiber p) (hs : SmoothSection E U s) (ht : SmoothSection E U t) :
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun p => inner ℂ (s p) (t p)) U :=
  (OriginalNativeUnitaryFrameNormalizesItsOwnDeterminant.the_same_native_hermitian_pair_and_determinant_are_smooth_on_open
    E U s t hU hs ht).1

private theorem chart_frame_smooth (E : NativeSU2Bundle.{u} S4) (a : S4) (j : Fin 2) :
    SmoothSection E (S4LocalTwistedCharts.fundamentalChart E a).baseSet (chartFrame E a j) := by
  let e := S4LocalTwistedCharts.fundamentalChart E a
  intro p hp
  apply ContMDiffAt.contMDiffWithinAt
  have hf := e.contMDiffAt_symmL (𝕜 := ℝ) (IB := 𝓡 4) (n := ∞) hp
  have hc : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, FiberModel)) ∞
      (fun q : S4 => TotalSpace.mk' FiberModel q (EuclideanSpace.basisFun (Fin 2) ℂ j)) p := by
    rw [Bundle.contMDiffAt_section]
    simpa using (contMDiffAt_const (I := 𝓡 4) (c := EuclideanSpace.basisFun (Fin 2) ℂ j) (x := p))
  apply (hf.clm_bundle_apply hc).congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hp] with q hq
  change TotalSpace.mk' FiberModel q (e.symmL ℂ q _) = TotalSpace.mk' FiberModel q (e.symmL ℝ q _)
  congr 1
  rw [e.symmL_apply hq, e.symmL_apply hq]

private theorem chart_read_smooth_at (E : NativeSU2Bundle.{u} S4) (a p : S4)
    (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (s : (q : S4) → E.Fiber q)
    (hs : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, FiberModel)) ∞ (fun q => TotalSpace.mk' FiberModel q (s q)) p) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, FiberModel) ∞
      (fun q => (S4LocalTwistedCharts.fundamentalChart E a).continuousLinearMapAt ℂ q (s q)) p := by
  let e := S4LocalTwistedCharts.fundamentalChart E a
  have hm : (⟨p, s p⟩ : TotalSpace FiberModel E.Fiber) ∈ e.source := e.mem_source.mpr hp
  have he := (e.contMDiffOn (IB := 𝓡 4) (n := ∞) _ hm).contMDiffAt (e.open_source.mem_nhds hm)
  apply ((he.comp p hs).snd).congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hp] with q hq
  exact e.continuousLinearMapAt_apply_of_mem ℂ hq (s q)

private theorem chart_coords_sum (E : NativeSU2Bundle.{u} S4) (a p : S4)
    (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet) (z : E.Fiber p) :
    (∑ i : Fin 2, ((S4LocalTwistedCharts.fundamentalChart E a).continuousLinearMapAt ℂ p z) i •
      chartFrame E a i p) = z := by
  let e := S4LocalTwistedCharts.fundamentalChart E a
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  let c := e.continuousLinearMapAt ℂ p z
  have hc : (∑ i : Fin 2, c i • b i) = c := by
    simpa only [b, EuclideanSpace.basisFun_repr] using b.sum_repr c
  calc
    (∑ i : Fin 2, c i • chartFrame E a i p) =
        e.symmL ℂ p (∑ i : Fin 2, c i • b i) := by
      change (∑ i : Fin 2, c i • e.symmL ℂ p (b i)) = _
      simp only [map_sum, map_smul]
    _ = z := by rw [hc]; exact e.symmL_continuousLinearMapAt hp z

private theorem scalar_coordinate_deriv (p : S4) (f : S4 → FiberModel)
    (hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ, FiberModel) f p)
    (i : Fin 2) (v : TangentSpace (𝓡 4) p) :
    mvfderiv (𝓡 4) (fun q => f q i) p v = mvfderiv (𝓡 4) f p v i := by
  let l := (EuclideanSpace.proj i : FiberModel →L[ℂ] ℂ).restrictScalars ℝ
  have hl : MDifferentiableAt 𝓘(ℝ, FiberModel) 𝓘(ℝ, ℂ) l (f p) := l.differentiableAt.mdifferentiableAt
  have h : mvfderiv (𝓡 4) (l ∘ f) p = l.comp (mvfderiv (𝓡 4) f p) := by
    rw [mvfderiv_comp p hl hf, mvfderiv_eq_fderiv, l.fderiv]
    rfl
  exact congrFun (congrArg DFunLike.coe h) v

private theorem scalar_mul_deriv {p : S4} {f g : S4 → ℂ}
    (hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) f p)
    (hg : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) g p) (v : TangentSpace (𝓡 4) p) :
    mvfderiv (𝓡 4) (fun q => f q * g q) p v =
      mvfderiv (𝓡 4) f p v * g p + f p * mvfderiv (𝓡 4) g p v := by
  have h : mvfderiv (𝓡 4) (fun q => f q * g q) p =
      f p • mvfderiv (𝓡 4) g p + g p • mvfderiv (𝓡 4) f p :=
    (hf.hasMFDerivAt.mul hg.hasMFDerivAt).mfderiv
  rw [h, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  ring

private theorem deriv_inverse (U : Set S4) (hU : IsOpen U) (g h : S4 → Mat)
    (hg : SmoothMatrix U g) (hh : SmoothMatrix U h)
    (hinv : ∀ q ∈ U, g q * h q = 1) (p : S4) (hp : p ∈ U) (v : TangentSpace (𝓡 4) p) :
    g p * deriv h p v = -(deriv g p v * h p) := by
  apply eq_neg_of_add_eq_zero_left
  ext i j
  have hdg (i k : Fin 2) :=
    ((hg i k p hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have hdh (k j : Fin 2) :=
    ((hh k j p hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have hz : (fun q => g q i 0 * h q 0 j + g q i 1 * h q 1 j) =ᶠ[𝓝 p]
      (fun _ : S4 => (1 : Mat) i j) := by
    filter_upwards [hU.mem_nhds hp] with q hq
    simpa only [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun (hinv q hq) i) j
  have hzder : mvfderiv (𝓡 4) (fun q => g q i 0 * h q 0 j + g q i 1 * h q 1 j) p v = 0 := by
    unfold mvfderiv
    rw [hz.mfderiv_eq, mfderiv_const]
    rfl
  have hzero : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) (fun q => g q i 0 * h q 0 j) p :=
    (hdg i 0).mul (hdh 0 j)
  have hone : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) (fun q => g q i 1 * h q 1 j) p :=
    (hdg i 1).mul (hdh 1 j)
  have hadd := mvfderiv_fun_add hzero hone
  rw [hadd, add_apply, scalar_mul_deriv (hdg i 0) (hdh 0 j),
    scalar_mul_deriv (hdg i 1) (hdh 1 j)] at hzder
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two, Matrix.zero_apply,
    deriv]
  linear_combination hzder

private theorem gauge_formula (g h dg dh B C : Mat) (hinv : g * h = 1)
    (hder : g * dh = -(dg * h)) (hconn : h * C = B * h + dh) :
    C = g * B * h - dg * h := by
  calc
    C = g * (h * C) := by rw [← mul_assoc, hinv, one_mul]
    _ = g * B * h - dg * h := by rw [hconn, mul_add, ← mul_assoc, hder, sub_eq_add_neg]

run_cmd recordBoundary "ORIGINAL_CHART_AND_INVERSE_DIFF"

private theorem pair_sum {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (b : Fin 2 → V) (z x : V) (c : Fin 2 → ℂ) (hz : (∑ i, c i • b i) = z) :
    (∑ i, inner ℂ x (b i) * c i) = inner ℂ x z := by
  rw [← hz, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_right, mul_comm]

private theorem frame_det {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (a : V [⋀^Fin 2]→L[ℂ] ℂ) (s t : Fin 2 → V) (ht : Orthonormal ℂ t)
    (hspan : ∀ z, (∑ i, inner ℂ (t i) z • t i) = z)
    (hsdet : a s = 1) (htdet : a t = 1) :
    (Matrix.of (fun i j => inner ℂ (t i) (s j)) : Mat).det = 1 := by
  have htop : ⊤ ≤ Submodule.span ℂ (Set.range t) := by
    intro z _
    have hz : (∑ i, inner ℂ (t i) z • t i) ∈ Submodule.span ℂ (Set.range t) :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    rwa [hspan z] at hz
  let b := OrthonormalBasis.mk ht htop
  have hb : (b : Fin 2 → V) = t := OrthonormalBasis.coe_mk ht htop
  have hcoe : (b.toBasis : Fin 2 → V) = t := hb
  have hmatrix : b.toBasis.toMatrix s = Matrix.of (fun i j => inner ℂ (t i) (s j)) := by
    ext i j
    change b.toBasis.repr (s j) i = inner ℂ (t i) (s j)
    change b.repr (s j) i = inner ℂ (t i) (s j)
    rw [b.repr_apply_apply, ← hb]
  have ha := a.toAlternatingMap.eq_smul_basis_det b.toBasis
  have heval := congrArg (fun T : V [⋀^Fin 2]→ₗ[ℂ] ℂ => T s) ha
  change a s = a (b.toBasis : Fin 2 → V) * b.toBasis.det s at heval
  rw [hcoe, htdet, one_mul, hsdet, b.toBasis.det_apply, hmatrix] at heval
  exact heval.symm

private theorem frame_product {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (s t : Fin 2 → V) (ht : Orthonormal ℂ t)
    (hs : ∀ z, (∑ i, inner ℂ (s i) z • s i) = z) :
    (Matrix.of (fun i j => inner ℂ (t i) (s j)) : Mat) *
      Matrix.of (fun i j => inner ℂ (s i) (t j)) = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  rw [pair_sum s (t j) (t i) _ (hs (t j))]
  exact orthonormal_iff_ite.mp ht i j

private theorem frame_adjoint {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (s t : Fin 2 → V) :
    (Matrix.of (fun i j => inner ℂ (s i) (t j)) : Mat) =
      (Matrix.of (fun i j => inner ℂ (t i) (s j)) : Mat).conjTranspose := by
  ext i j
  exact (inner_conj_symm (𝕜 := ℂ) (s i) (t j)).symm

private theorem chart_products (E : NativeSU2Bundle.{u} S4) (a p : S4) (s : Frame E)
    (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (hs : Orthonormal ℂ (fun i => s i p))
    (hsum : ∀ z, (∑ i : Fin 2, inner ℂ (s i p) z • s i p) = z) :
    readFrame s (chartFrame E a) p * chartRead E a s p = 1 ∧
    chartRead E a s p * readFrame s (chartFrame E a) p = 1 := by
  let e := S4LocalTwistedCharts.fundamentalChart E a
  constructor
  · ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [pair_sum (fun i => chartFrame E a i p) (s j p) (s i p) _
      (chart_coords_sum E a p hp (s j p))]
    exact orthonormal_iff_ite.mp hs i j
  · ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    have hb := congrArg (fun v => (e.continuousLinearMapAt ℂ p v) i) (hsum (chartFrame E a j p))
    simp only [map_sum, map_smul] at hb
    calc
      _ = (e.continuousLinearMapAt ℂ p (chartFrame E a j p)) i := by
        rw [← hb]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ = _ := by
        change (e.continuousLinearMapAt ℂ p (e.symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ j))) i = _
        rw [e.continuousLinearMapAt_symmL hp]
        simp [EuclideanSpace.basisFun_apply]

private theorem complex_section_smul_at (E : NativeSU2Bundle.{u} S4)
    (f : S4 → ℂ) (s : (q : S4) → E.Fiber q) (p : S4)
    (hf : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ f p)
    (hs : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, FiberModel)) ∞
      (fun q => TotalSpace.mk' FiberModel q (s q)) p) :
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, FiberModel)) ∞
      (fun q => TotalSpace.mk' FiberModel q (f q • s q)) p := by
  rw [Bundle.contMDiffAt_section] at hs ⊢
  let e := trivializationAt FiberModel E.Fiber p
  have hp : p ∈ e.baseSet := mem_baseSet_trivializationAt FiberModel E.Fiber p
  have h : ContMDiffAt (𝓡 4) 𝓘(ℝ, FiberModel) ∞ (fun q => f q • (e ⟨q, s q⟩).2) p :=
    (contDiff_smul (𝕜 := ℝ) (𝕜' := ℂ) (F := FiberModel)).contMDiff.contMDiffAt.comp p
      (hf.prodMk_space hs)
  apply h.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hp] with q hq
  exact (e.linear ℂ hq).2 (f q) (s q)

private theorem connection_frame_expansion (E : NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) FiberModel E.Fiber) (hC : ComplexLeibniz E A)
    (U : Set S4) (hU : IsOpen U) (s t : Frame E)
    (hs : SmoothFrame E U s) (ht : SmoothFrame E U t)
    (horth : ∀ p ∈ U, Orthonormal ℂ (fun i => s i p))
    (hspan : ∀ p ∈ U, ∀ z, (∑ i : Fin 2, inner ℂ (s i p) z • s i p) = z)
    (p : S4) (hp : p ∈ U) (v : TangentSpace (𝓡 4) p) (i j : Fin 2) :
    inner ℂ (s i p) (A (t j) p v) =
      (Γ A s p v * readFrame s t p + deriv (readFrame s t) p v) i j := by
  let c (k : Fin 2) (q : S4) := inner ℂ (s k q) (t j q)
  let σ (k : Fin 2) (q : S4) := c k q • s k q
  have hc (k : Fin 2) : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (c k) U :=
    smooth_pair E U hU (s k) (t j) (hs k) (ht j)
  have hσ (k : Fin 2) := complex_section_smul_at E (c k) (s k) p
    ((hc k p hp).contMDiffAt (hU.mem_nhds hp))
    ((hs k p hp).contMDiffAt (hU.mem_nhds hp))
  have hsum : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, FiberModel)) ∞
      (fun q => TotalSpace.mk' FiberModel q ((σ 0 + σ 1) q)) p :=
    (hσ 0).add_section (hσ 1)
  have he : ∀ᶠ q in 𝓝 p, t j q = (σ 0 + σ 1) q := by
    filter_upwards [hU.mem_nhds hp] with q hq
    simpa only [Fin.sum_univ_two, σ, c, Pi.add_apply] using (hspan q hq (t j q)).symm
  have hloc := A.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (((ht j p hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp))
    (hsum.mdifferentiableAt (by simp)) Filter.univ_mem he
  have hadd := A.isCovariantDerivativeOnUniv.add
    ((hσ 0).mdifferentiableAt (by simp)) ((hσ 1).mdifferentiableAt (by simp)) (Set.mem_univ p)
  have h0 := S4FundamentalConnectionCoordinates.fundamental_local_complex_leibniz E A hC
    U hU (c 0) (s 0) (hc 0) (hs 0) p hp v
  have h1 := S4FundamentalConnectionCoordinates.fundamental_local_complex_leibniz E A hC
    U hU (c 1) (s 1) (hc 1) (hs 1) p hp v
  have hA : A (t j) p v =
      (c 0 p • A (s 0) p v + mvfderiv (𝓡 4) (c 0) p v • s 0 p) +
      (c 1 p • A (s 1) p v + mvfderiv (𝓡 4) (c 1) p v • s 1 p) := by
    rw [hloc, hadd]
    simp only [add_apply]
    rw [h0, h1]
  rw [hA]
  simp only [inner_add_right, inner_smul_right, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Γ, readFrame, deriv]
  have horth' := orthonormal_iff_ite.mp (horth p hp) i
  rw [horth' 0, horth' 1]
  fin_cases i <;> simp [c] <;> ring

private theorem two_frames_connection (E : NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) FiberModel E.Fiber) (hC : ComplexLeibniz E A)
    (U : Set S4) (hU : IsOpen U) (s t : Frame E)
    (hs : SmoothFrame E U s) (ht : SmoothFrame E U t)
    (hus : UnitaryFrame E U s) (hut : UnitaryFrame E U t) :
    SmoothMatrix U (readFrame t s) ∧ SmoothMatrix U (readFrame s t) ∧
    ∀ p ∈ U,
      readFrame t s p ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      readFrame s t p = (readFrame t s p).conjTranspose ∧
      readFrame t s p * readFrame s t p = 1 ∧ readFrame s t p * readFrame t s p = 1 ∧
      ∀ v, Γ A t p v = readFrame t s p * Γ A s p v * readFrame s t p -
        deriv (readFrame t s) p v * readFrame s t p := by
  have hg : SmoothMatrix U (readFrame t s) := fun i j => smooth_pair E U hU _ _ (ht i) (hs j)
  have hh : SmoothMatrix U (readFrame s t) := fun i j => smooth_pair E U hU _ _ (hs i) (ht j)
  have hgh (p : S4) (hp : p ∈ U) : readFrame t s p * readFrame s t p = 1 :=
    frame_product _ _ (hut p hp).1 (hus p hp).2.2
  refine ⟨hg, hh, fun p hp => ?_⟩
  have hadj : readFrame s t p = (readFrame t s p).conjTranspose := frame_adjoint _ _
  have hsu : readFrame t s p ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, ?_⟩
    · rw [Matrix.star_eq_conjTranspose, ← hadj]
      exact hgh p hp
    · exact frame_det (E.determinant p) _ _ (hut p hp).1 (hut p hp).2.2
        (hus p hp).2.1 (hut p hp).2.1
  refine ⟨hsu, hadj, hgh p hp, frame_product _ _ (hus p hp).1 (hut p hp).2.2, fun v => ?_⟩
  apply gauge_formula _ _ _ _ _ _ (hgh p hp) (deriv_inverse U hU _ _ hg hh hgh p hp v)
  ext i j
  calc
    _ = inner ℂ (s i p) (A (t j) p v) := by
      simp only [Matrix.mul_apply, Matrix.of_apply, readFrame, Γ]
      exact pair_sum (fun k => t k p) _ _ _ ((hut p hp).2.2 (A (t j) p v))
    _ = _ := connection_frame_expansion E A hC U hU s t hs ht
      (fun q hq => (hus q hq).1) (fun q hq => (hus q hq).2.2) p hp v i j

run_cmd recordBoundary "ACTUAL_UNITARY_FRAME_CHANGE"

private theorem smooth_product_at {z : TangentBundle (𝓡 4) S4}
    {f g : TangentBundle (𝓡 4) S4 → ℂ}
    (hf : ContMDiffAt (𝓡 4).tangent 𝓘(ℝ, ℂ) ∞ f z)
    (hg : ContMDiffAt (𝓡 4).tangent 𝓘(ℝ, ℂ) ∞ g z) :
    ContMDiffAt (𝓡 4).tangent 𝓘(ℝ, ℂ) ∞ (fun t => f t * g t) z :=
  (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ) (n := ∞)).contMDiff.contMDiffAt.comp z
    (hf.prodMk_space hg)

private theorem connection_coefficients_smooth (E : NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) FiberModel E.Fiber)
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    (O : Set S4) (s : Frame E) (hO : IsOpen O) (hs : SmoothFrame E O s) (i j : Fin 2) :
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℂ) ∞
      (fun z : TangentBundle (𝓡 4) S4 => Γ A s z.proj z.snd i j)
      ((fun z : TangentBundle (𝓡 4) S4 => z.proj) ⁻¹' O) := by
  intro z hz
  apply ContMDiffAt.contMDiffWithinAt
  let e := S4LocalTwistedCharts.fundamentalChart E z.proj
  have hze : z.proj ∈ e.baseSet := mem_baseSet_trivializationAt FiberModel E.Fiber z.proj
  have hproj : ContMDiffAt (𝓡 4).tangent (𝓡 4) ∞
      (fun t : TangentBundle (𝓡 4) S4 => t.proj) z :=
    (Bundle.contMDiff_proj (TangentSpace (𝓡 4))).contMDiffAt
  have hlocal := S4FundamentalConnectionCoordinates.fundamental_connection_local_smooth E A hA O hO
  have hsj : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, FiberModel)) (∞ + 1)
      (fun p => TotalSpace.mk' FiberModel p (s j p)) O := by simpa using hs j
  have hform := (hlocal.contMDiff hsj z.proj hz).contMDiffAt (hO.mem_nhds hz)
  have happ := (hform.comp z hproj).clm_bundle_apply contMDiffAt_id
  have hmem : (⟨z.proj, A (s j) z.proj z.snd⟩ : TotalSpace FiberModel E.Fiber) ∈ e.source :=
    e.mem_source.mpr hze
  have he := (e.contMDiffOn (IB := 𝓡 4) (n := ∞) _ hmem).contMDiffAt (e.open_source.mem_nhds hmem)
  let c (t : TangentBundle (𝓡 4) S4) := e.continuousLinearMapAt ℂ t.proj (A (s j) t.proj t.snd)
  have hc : ContMDiffAt (𝓡 4).tangent 𝓘(ℝ, FiberModel) ∞ c z := by
    apply ((he.comp z happ).snd).congr_of_eventuallyEq
    filter_upwards [hproj.continuousAt (e.open_baseSet.mem_nhds hze)] with t ht
    exact e.continuousLinearMapAt_apply_of_mem ℂ ht (A (s j) t.proj t.snd)
  let b := chartFrame E z.proj
  have hU : IsOpen (O ∩ e.baseSet) := hO.inter e.open_baseSet
  have hpair (k : Fin 2) : ContMDiffAt (𝓡 4).tangent 𝓘(ℝ, ℂ) ∞
      (fun t : TangentBundle (𝓡 4) S4 => inner ℂ (s i t.proj) (b k t.proj)) z := by
    have hh := smooth_pair E (O ∩ e.baseSet) hU (s i) (b k)
      ((hs i).mono inter_subset_left) ((chart_frame_smooth E z.proj k).mono inter_subset_right)
    exact ((hh z.proj ⟨hz, hze⟩).contMDiffAt (hU.mem_nhds ⟨hz, hze⟩)).comp z hproj
  have hcoord (k : Fin 2) : ContMDiffAt (𝓡 4).tangent 𝓘(ℝ, ℂ) ∞
      (fun t : TangentBundle (𝓡 4) S4 => c t k) z :=
    (((EuclideanSpace.proj k : FiberModel →L[ℂ] ℂ).restrictScalars ℝ).contDiff.contMDiff.contMDiffAt).comp z hc
  apply ((smooth_product_at (hpair 0) (hcoord 0)).add
    (smooth_product_at (hpair 1) (hcoord 1))).congr_of_eventuallyEq
  filter_upwards [hproj.continuousAt (e.open_baseSet.mem_nhds hze)] with t ht
  have hsum := chart_coords_sum E z.proj t.proj ht (A (s j) t.proj t.snd)
  have hval := pair_sum (fun k => b k t.proj) (A (s j) t.proj t.snd) (s i t.proj) (fun k => c t k) hsum
  simpa only [Γ, Matrix.of_apply, Fin.sum_univ_two, Pi.add_apply] using hval.symm

run_cmd recordBoundary "ACTUAL_TANGENT_CONNECTION_COEFFICIENTS"

private theorem ordinary_chart_connection (E : NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) FiberModel E.Fiber) (hC : ComplexLeibniz E A)
    (U : Set S4) (hU : IsOpen U) (s : Frame E) (a : S4)
    (hsub : U ⊆ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (hs : SmoothFrame E U s) (hus : UnitaryFrame E U s) :
    SmoothMatrix U (readFrame s (chartFrame E a)) ∧ SmoothMatrix U (chartRead E a s) ∧
    ∀ p ∈ U, readFrame s (chartFrame E a) p * chartRead E a s p = 1 ∧
      chartRead E a s p * readFrame s (chartFrame E a) p = 1 ∧
      ∀ v, Γ A s p v =
        readFrame s (chartFrame E a) p * S4FundamentalConnectionCoordinates.fundamentalGamma E A a p v *
          chartRead E a s p - deriv (readFrame s (chartFrame E a)) p v * chartRead E a s p := by
  let e := S4LocalTwistedCharts.fundamentalChart E a
  let h := chartRead E a s
  let g := readFrame s (chartFrame E a)
  have hg : SmoothMatrix U g := fun i j =>
    smooth_pair E U hU (s i) (chartFrame E a j) (hs i) ((chart_frame_smooth E a j).mono hsub)
  have hvec (j : Fin 2) (p : S4) (hp : p ∈ U) :
      ContMDiffAt (𝓡 4) 𝓘(ℝ, FiberModel) ∞ (fun q => e.continuousLinearMapAt ℂ q (s j q)) p :=
    chart_read_smooth_at E a p (hsub hp) (s j) ((hs j p hp).contMDiffAt (hU.mem_nhds hp))
  have hh : SmoothMatrix U h := by
    intro i j p hp
    apply ContMDiffAt.contMDiffWithinAt
    exact (((EuclideanSpace.proj i : FiberModel →L[ℂ] ℂ).restrictScalars ℝ).contDiff.contMDiff.contMDiffAt).comp p
      (hvec j p hp)
  have hinv (p : S4) (hp : p ∈ U) : g p * h p = 1 ∧ h p * g p = 1 :=
    chart_products E a p s (hsub hp) (hus p hp).1 (hus p hp).2.2
  refine ⟨hg, hh, fun p hp => ⟨(hinv p hp).1, (hinv p hp).2, fun v => ?_⟩⟩
  apply gauge_formula (g p) (h p) (deriv g p v) (deriv h p v) _ _
    (hinv p hp).1 (deriv_inverse U hU g h hg hh (fun q hq => (hinv q hq).1) p hp v)
  ext i j
  let coord := fun q : S4 => e.continuousLinearMapAt ℂ q (s j q)
  have hexpand :=
    S4FundamentalConnectionCoordinates.fundamental_actual_coordinate_expansion
      E A hC a U hU hsub (s j) (hs j) p hp v
  have hcoord := congrArg (fun z : FiberModel => z i) hexpand
  have hdiff := scalar_coordinate_deriv p coord ((hvec j p hp).mdifferentiableAt (by simp)) i v
  have heval : (h p * Γ A s p v) i j = (e.continuousLinearMapAt ℂ p (A (s j) p v)) i := by
    have hb := congrArg (fun v => (e.continuousLinearMapAt ℂ p v) i) ((hus p hp).2.2 (A (s j) p v))
    simp only [map_sum, map_smul] at hb
    simp only [h, chartRead, Γ, Matrix.mul_apply, Matrix.of_apply]
    rw [← hb]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [heval]
  change (e.continuousLinearMapAt ℂ p (A (s j) p v)) i =
    (S4FundamentalConnectionCoordinates.fundamentalGamma E A a p v * h p) i j +
      mvfderiv (𝓡 4) (fun q => coord q i) p v
  rw [hdiff]
  simpa [coord, e, h, chartRead, S4NativeSpinBundles.matrixActionComplex,
    Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, add_comm, mul_comm] using hcoord

run_cmd recordBoundary "ACTUAL_ORDINARY_CHART_TRANSITION"


theorem the_original_native_frames_have_their_exact_connection_transition :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4)
  (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
  (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
  (hC : ∀ (f : S4StereographicMetric.S4 → ℂ) (s : (q : S4StereographicMetric.S4) → E.Fiber q),
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
    ∀ (q : S4StereographicMetric.S4) (v : TangentSpace (𝓡 4) q),
      A (fun t => f t • s t) q v = f q • A s q v + (mvfderiv (𝓡 4) f q v) • s q),
let S := S4StereographicMetric.S4;
let F := ASDSectors.SU2Model;
let K := Matrix (Fin 2) (Fin 2) ℂ;
let Vec := fun p : S => TangentSpace (𝓡 4) p;
let Frame := Fin 2 → (p : S) → E.Fiber p;
let Smooth := fun (O : Set S) (s : Frame) =>
  ∀ i : Fin 2, ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, F)) ∞
    (fun p => Bundle.TotalSpace.mk' F p (s i p)) O;
let Unitary := fun (O : Set S) (s : Frame) =>
  ∀ p ∈ O, Orthonormal ℂ (fun i : Fin 2 => s i p) ∧
    E.determinant p (fun i : Fin 2 => s i p) = 1 ∧
    ∀ z : E.Fiber p, (∑ i : Fin 2, inner ℂ (s i p) z • s i p) = z;
let Γ := fun (s : Frame) (p : S) (v : Vec p) =>
  Matrix.of (fun i j : Fin 2 => inner ℂ (s i p) (A (s j) p v));
let readFrame := fun (t s : Frame) (p : S) =>
  Matrix.of (fun i j : Fin 2 => inner ℂ (t i p) (s j p));
let deriv := fun (q : S → K) (p : S) (v : Vec p) =>
  Matrix.of (fun i j : Fin 2 => mvfderiv (𝓡 4) (fun x : S => q x i j) p v);
let SmoothMat := fun (U : Set S) (M : S → K) =>
  ∀ i j : Fin 2, ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun p => M p i j) U;
(∀ (O : Set S) (s : Frame), IsOpen O → Smooth O s →
  ∀ i j : Fin 2, ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℂ) ∞
    (fun t : TangentBundle (𝓡 4) S => Γ s t.proj t.snd i j)
    ((fun t : TangentBundle (𝓡 4) S => t.proj) ⁻¹' O)) ∧
(∀ (Oi Oo : Set S) (s t : Frame),
  IsOpen Oi → IsOpen Oo → Smooth Oi s → Smooth Oo t → Unitary Oi s → Unitary Oo t →
  let O := Oi ∩ Oo;
  let g := readFrame t s;
  let h := readFrame s t;
  SmoothMat O g ∧ SmoothMat O h ∧
  ∀ p ∈ O,
    g p ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
    h p = (g p).conjTranspose ∧ g p * h p = 1 ∧ h p * g p = 1 ∧
    ∀ v : Vec p, Γ t p v = g p * Γ s p v * h p - deriv g p v * h p) ∧
∀ (O : Set S) (s : Frame) (a : S), IsOpen O → Smooth O s → Unitary O s →
  let e := S4LocalTwistedCharts.fundamentalChart E a;
  let U := O ∩ e.baseSet;
  let h := fun p : S => Matrix.of (fun i j : Fin 2 => (e.continuousLinearMapAt ℂ p (s j p)) i);
  let g := fun p : S => Matrix.of (fun i j : Fin 2 => inner ℂ (s i p)
    (e.symmL ℂ p ((EuclideanSpace.basisFun (Fin 2) ℂ) j)));
  let Γa := S4FundamentalConnectionCoordinates.fundamentalGamma E A a;
  SmoothMat U g ∧ SmoothMat U h ∧
  ∀ p ∈ U, g p * h p = 1 ∧ h p * g p = 1 ∧
    ∀ v : Vec p, Γ s p v = g p * Γa p v * h p - deriv g p v * h p := by
  intro E A hA hC S F K Vec Frame Smooth Unitary Γ₀ read₀ deriv₀ SmoothMat
  refine ⟨connection_coefficients_smooth E A hA, ?_, ?_⟩
  · intro Oi Oo s t hOi hOo hs ht hus hut O g h
    exact two_frames_connection E A hC O (hOi.inter hOo) s t
      (fun i => (hs i).mono inter_subset_left) (fun i => (ht i).mono inter_subset_right)
      (fun p hp => hus p hp.1) (fun p hp => hut p hp.2)
  · intro O s a hO hs hus e U h g Γa
    exact ordinary_chart_connection E A hC U (hO.inter e.open_baseSet) s a
      inter_subset_right (fun i => (hs i).mono inter_subset_left) (fun p hp => hus p hp.1)

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalNativeFramesHaveTheirExactConnectionTransition
