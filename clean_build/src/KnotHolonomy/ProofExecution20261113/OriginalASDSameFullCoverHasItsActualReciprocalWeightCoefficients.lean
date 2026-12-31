import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianHasItsLiteralFullCoverCoefficients
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceScalarWeightHasItsActualReciprocalGreenAdjoint
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightedEndUsesItsActualTimeCutoffAndDrift

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSameFullCoverHasItsActualReciprocalWeightCoefficients

universe u

open _root_.Topology
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1276:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_a95a640ca729_B1276_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

set_option linter.unusedVariables false in
private def literalOriginalJudgment : Prop :=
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
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight →
  (∀ p : P, 0 < S.weight p) →
  ∀ s : Completion.Surface disk,
    let C := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    let pc := fun z : ASDAdjoint.OffAxisSource (G := G) ν C.chart =>
      ASDAdjoint.coverPoint ν C.chart z;
    let EndA := ad →L[ℝ] ad;
    ∀ (w : Model 4 → ℝ), ContDiffOn ℝ ∞ w U → (∀ x ∈ U, 0 < w x) →
      (∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart, w z.val = S.weight (pc z)) →
    ∃ (gc : SmoothMetric (n := 4) (Model 4))
        (B : Model 4 → Model 4 →L[ℝ] ad →L[ℝ] ad),
      ASDAdjoint.CoverConnectionCondition E C J Aref Dref B ∧
      (∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart, ∀ u v : Model 4,
        gc.tensor z.val ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm u)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v) =
        g.tensor (pc z) (ASDAdjoint.coverTangent ν C.chart z u)
          (ASDAdjoint.coverTangent ν C.chart z v)) ∧
      let gram := fun x : Model 4 => (fun i j : Fin 4 =>
        gc.tensor x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (dir i))
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (dir j)) : Matrix (Fin 4) (Fin 4) ℝ);
      let Γ := fun (i j k : Fin 4) (x : Model 4) =>
        (originalCoverChristoffelLinear gc x (dir i) (dir j)).ofLp k;
      let I := ContinuousLinearMap.id ℝ ad;
      let Bφ := fun (i : Fin 4) (x : Model 4) =>
        B x (dir i) + ((w x)⁻¹ * fderiv ℝ w x (dir i)) • I;
      let lower := fun (k : Fin 4) (x : Model 4) =>
        (-∑ i : Fin 4, ∑ j : Fin 4, ((@Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (gram x)) i j) •
          (((if j = k then Bφ i x else 0) + (if i = k then Bφ j x else 0)) - (Γ i j k x) • I) : EndA);
      let zero := fun x : Model 4 =>
        (-∑ i : Fin 4, ∑ j : Fin 4, ((@Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (gram x)) i j) •
          (fderiv ℝ (Bφ j) x (dir i) + (Bφ i x).comp (Bφ j x) -
            ∑ k : Fin 4, (Γ i j k x) • Bφ k x) : EndA);
      ContDiffOn ℝ ∞ gram U ∧ (∀ x ∈ U,Matrix.PosDef (gram x)) ∧
      (∀ i, ContDiffOn ℝ ∞ (lower i) U) ∧ ContDiffOn ℝ ∞ zero U ∧
      (∀ (T : ASDAdjoint.CovariantTensor E 0) (θ : Model 4 → ad),
        CovariantSobolev.SmoothTensor ad T → ContDiffOn ℝ ∞ θ U →
        (∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart,
          θ z.val = C.fiberIsometry z (T (pc z) 0)) →
        ∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart,
          C.fiberIsometry z (((S.weight (pc z))⁻¹) •
              scalarNativeDeltaCore E J g Aref Dref (fun p => S.weight p • T p) (pc z) 0) =
            -(∑ i : Fin 4, ∑ j : Fin 4, ((@Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (gram z.val)) i j) •
                fderiv ℝ (fun x => fderiv ℝ θ x (dir j)) z.val (dir i)) +
            (∑ i : Fin 4, lower i z.val (fderiv ℝ θ z.val (dir i))) + zero z.val (θ z.val)) ∧
      let V := Model 4;
      let Mat := Matrix (Fin 4) (Fin 4) ℝ;
      let mi := fun (M : Mat) => @Inv.inv Mat Matrix.inv M;
      let r := fun x : V => ((w x)⁻¹)^2;
      let δr := fun i x => fderiv ℝ r x (dir i);
      let δδr := fun i j x => fderiv ℝ (δr j) x (dir i);
      let lowerDual := fun k x => lower k x -
        ((w x)^2 * ∑ i : Fin 4, (mi (gram x) i k + mi (gram x) k i) * δr i x) • I;
      let zeroDual := fun x => zero x + (w x)^2 •
        ((∑ i : Fin 4, (δr i x) • lower i x) -
          (∑ i : Fin 4, ∑ j : Fin 4, mi (gram x) i j * δδr i j x) • I);
      let Op := fun (B' : Fin 4 → V → EndA) (C' : V → EndA) (f : V → ad) (x : V) =>
        -(∑ i : Fin 4, ∑ j : Fin 4, mi (gram x) i j •
          fderiv ℝ (fun y => fderiv ℝ f y (dir j)) x (dir i)) +
        (∑ i : Fin 4, B' i x (fderiv ℝ f x (dir i))) + C' x (f x);
      let Q := Op lowerDual zeroDual;
      (∀ i, ContDiffOn ℝ ∞ (lowerDual i) U) ∧ ContDiffOn ℝ ∞ zeroDual U ∧
      (∀ (f : V → ad), ContDiffOn ℝ ∞ f U → ∀ x ∈ U,
        Q f x = (w x)^2 • Op lower zero (fun y => r y • f y) x) ∧
      (∀ f : V → ad, ContDiff ℝ ∞ f → ContinuousOn (Q f) U ∧ tsupport (Q f) ⊆ tsupport f) ∧
      ∀ (T : ASDAdjoint.CovariantTensor E 0) (θ : V → ad),
        CovariantSobolev.SmoothTensor ad T → ContDiffOn ℝ ∞ θ U →
        (∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart, θ z.val = C.fiberIsometry z (T (pc z) 0)) →
        ∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart,
          C.fiberIsometry z ((S.weight (pc z)) •
            scalarNativeDeltaCore E J g Aref Dref (fun p => (S.weight p)⁻¹ • T p) (pc z) 0) =
            Q θ z.val


run_cmd recordBoundary "LITERAL_PRODUCTION_TYPE_ELABORATED"

private abbrev X4 := Model 4
private abbrev Ad := ASDAdjoint.AdjointModel
private abbrev EndAd := Ad →L[ℝ] Ad
private abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℝ
private abbrev axis (i : Fin 4) : X4 := EuclideanSpace.single i 1
private abbrev localOperator (gram : X4 → Mat4) (lower : Fin 4 → X4 → EndAd)
    (zero : X4 → EndAd) (f : X4 → Ad) (x : X4) : Ad :=
  -(∑ i : Fin 4, ∑ j : Fin 4, ((@Inv.inv Mat4 Matrix.inv (gram x)) i j) •
      fderiv ℝ (fun y => fderiv ℝ f y (axis j)) x (axis i)) +
    (∑ i : Fin 4, lower i x (fderiv ℝ f x (axis i))) + zero x (f x)

private theorem det_smooth {U : Set X4} {G : X4 → Mat4}
    (h : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) U) :
    ContDiffOn ℝ ∞ (fun x => Matrix.det (G x)) U := by
  simp only [Matrix.det_apply']
  apply ContDiffOn.sum
  intro p _
  exact contDiffOn_const.mul (contDiffOn_prod (fun i _ => h (p i) i))

private theorem gram_inverse_entry_smooth {U : Set X4} {G : X4 → Mat4}
    (h : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) U)
    (hG : ∀ x ∈ U, Matrix.det (G x) ≠ 0) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => (@Inv.inv Mat4 Matrix.inv (G x)) i j) U := by
  have hAdj : ContDiffOn ℝ ∞ (fun x => (Matrix.adjugate (G x)) i j) U := by
    simp only [Matrix.adjugate_apply]
    apply det_smooth
    intro a c
    by_cases ha : a = j
    · subst a
      simp only [Matrix.updateRow_self]
      exact contDiffOn_const
    · simp only [Matrix.updateRow_ne ha]
      exact h a c
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  exact ((det_smooth h).inv hG).mul hAdj

private theorem direction_smooth (f : X4 → Ad) (hf : ContDiff ℝ ∞ f) (i : Fin 4) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ f x (axis i)) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

private theorem local_operator_smooth {U : Set X4} {gram : X4 → Mat4}
    {lower : Fin 4 → X4 → EndAd} {zero : X4 → EndAd}
    (hgram : ContDiffOn ℝ ∞ gram U) (hpos : ∀ x ∈ U, Matrix.PosDef (gram x))
    (hlower : ∀ i, ContDiffOn ℝ ∞ (lower i) U) (hzero : ContDiffOn ℝ ∞ zero U)
    {f : X4 → Ad} (hf : ContDiff ℝ ∞ f) : ContDiffOn ℝ ∞ (localOperator gram lower zero f) U := by
  have hentry (i j : Fin 4) : ContDiffOn ℝ ∞ (fun x => gram x i j) U := by
    exact (contDiffOn_pi.mp (contDiffOn_pi.mp hgram i)) j
  have hinv (i j : Fin 4) : ContDiffOn ℝ ∞
      (fun x => (@Inv.inv Mat4 Matrix.inv (gram x)) i j) U :=
    gram_inverse_entry_smooth hentry (fun x hx =>
      isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (hpos x hx).isUnit)) i j
  have hPrincipal : ContDiffOn ℝ ∞ (fun x => ∑ i : Fin 4, ∑ j : Fin 4,
      (@Inv.inv Mat4 Matrix.inv (gram x) i j) •
        fderiv ℝ (fun y => fderiv ℝ f y (axis j)) x (axis i)) U := by
    apply ContDiffOn.sum
    intro i _
    apply ContDiffOn.sum
    intro j _
    exact (hinv i j).smul
      (direction_smooth (fun y => fderiv ℝ f y (axis j)) (direction_smooth f hf j) i).contDiffOn
  have hLower : ContDiffOn ℝ ∞ (fun x => ∑ i : Fin 4, lower i x (fderiv ℝ f x (axis i))) U :=
    ContDiffOn.sum fun i _ => (hlower i).clm_apply (direction_smooth f hf i).contDiffOn
  exact (hPrincipal.neg.add hLower).add (hzero.clm_apply hf.contDiffOn)

private theorem local_operator_germ (gram : X4 → Mat4) (lower : Fin 4 → X4 → EndAd)
    (zero : X4 → EndAd) {f g : X4 → Ad} {x : X4} (hfg : f =ᶠ[𝓝 x] g) :
    localOperator gram lower zero f x = localOperator gram lower zero g x := by
  have h₂ (j : Fin 4) : (fun y => fderiv ℝ f y (axis j)) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ g y (axis j)) := hfg.fderiv.fun_comp (fun L => L (axis j))
  have hPrincipal :
      (∑ i : Fin 4, ∑ j : Fin 4, (@Inv.inv Mat4 Matrix.inv (gram x) i j) •
        fderiv ℝ (fun y => fderiv ℝ f y (axis j)) x (axis i)) =
      (∑ i : Fin 4, ∑ j : Fin 4, (@Inv.inv Mat4 Matrix.inv (gram x) i j) •
        fderiv ℝ (fun y => fderiv ℝ g y (axis j)) x (axis i)) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun D : X4 →L[ℝ] Ad => (@Inv.inv Mat4 Matrix.inv (gram x) i j) • D (axis i))
      (h₂ j).fderiv_eq
  unfold localOperator
  rw [hPrincipal, hfg.fderiv_eq, hfg.eq_of_nhds]

private theorem local_operator_support (gram : X4 → Mat4) (lower : Fin 4 → X4 → EndAd)
    (zero : X4 → EndAd) (f : X4 → Ad) :
    tsupport (localOperator gram lower zero f) ⊆ tsupport f := by
  apply closure_minimal ?_ (isClosed_tsupport f)
  intro x hx
  by_contra h
  have he : f =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds h] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  exact hx ((local_operator_germ gram lower zero he).trans (by simp [localOperator]))

run_cmd recordBoundary "ACTUAL_LOCAL_OPERATOR_AND_INVERSE_GRAM"


private abbrev jet {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 4) (f : X4 → F) (x : X4) := fderiv ℝ f x (axis i)

private theorem jet_on_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set X4} (hU : IsOpen U) {f : X4 → F} (hf : ContDiffOn ℝ ∞ f U) (i : Fin 4) :
    ContDiffOn ℝ ∞ (jet i f) U :=
  (hf.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

private theorem jet_add_of_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set X4} (hU : IsOpen U) {f g : X4 → F}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    (i : Fin 4) {x : X4} (hx : x ∈ U) :
    jet i (fun y => f y + g y) x = jet i f x + jet i g x := by
  have hF := (hf.differentiableOn (by simp) x hx).differentiableAt (hU.mem_nhds hx)
  have hG := (hg.differentiableOn (by simp) x hx).differentiableAt (hU.mem_nhds hx)
  change fderiv ℝ (fun y => f y + g y) x (axis i) = _
  rw [fderiv_fun_add hF hG]
  rfl

private theorem jet_smul_of_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set X4} (hU : IsOpen U) {r : X4 → ℝ} {f : X4 → F}
    (hr : ContDiffOn ℝ ∞ r U) (hf : ContDiffOn ℝ ∞ f U)
    (i : Fin 4) {x : X4} (hx : x ∈ U) :
    jet i (fun y => r y • f y) x = r x • jet i f x + jet i r x • f x := by
  have hR := (hr.differentiableOn (by simp) x hx).differentiableAt (hU.mem_nhds hx)
  have hF := (hf.differentiableOn (by simp) x hx).differentiableAt (hU.mem_nhds hx)
  change fderiv ℝ (fun y => r y • f y) x (axis i) = _
  rw [fderiv_fun_smul hR hF]
  rfl

private theorem jet_smul_twice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set X4} (hU : IsOpen U) {r : X4 → ℝ} {f : X4 → F}
    (hr : ContDiffOn ℝ ∞ r U) (hf : ContDiffOn ℝ ∞ f U)
    (i j : Fin 4) {x : X4} (hx : x ∈ U) :
    jet i (jet j (fun y => r y • f y)) x = r x • jet i (jet j f) x +
      jet i r x • jet j f x + (jet j r x • jet i f x + jet i (jet j r) x • f x) := by
  have he : jet j (fun y => r y • f y) =ᶠ[𝓝 x] (fun y => r y • jet j f y + jet j r y • f y) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact jet_smul_of_smooth hU hr hf j hy
  rw [show jet i (jet j (fun y => r y • f y)) x =
    jet i (fun y => r y • jet j f y + jet j r y • f y) x from
      congrArg (fun D : X4 →L[ℝ] F => D (axis i)) he.fderiv_eq]
  have hLeft : ContDiffOn ℝ ∞ (fun y => r y • jet j f y) U := hr.smul (jet_on_smooth hU hf j)
  have hRight : ContDiffOn ℝ ∞ (fun y => jet j r y • f y) U := (jet_on_smooth hU hr j).smul hf
  rw [jet_add_of_smooth hU hLeft hRight i hx,
    jet_smul_of_smooth hU hr (jet_on_smooth hU hf j) i hx,
    jet_smul_of_smooth hU (jet_on_smooth hU hr j) hf i hx]

private theorem cross_weights {F : Type*} [AddCommGroup F] [Module ℝ F]
    (M : Fin 4 → Fin 4 → ℝ) (dr : Fin 4 → ℝ) (df : Fin 4 → F) :
    (∑ i : Fin 4, ∑ j : Fin 4, M i j • (dr i • df j)) +
      (∑ i : Fin 4, ∑ j : Fin 4, M i j • (dr j • df i)) =
      ∑ k : Fin 4, (∑ i : Fin 4, (M i k + M k i) * dr i) • df k := by
  conv_lhs => arg 1; rw [Finset.sum_comm]
  simp only [smul_smul, add_mul, Finset.sum_add_distrib, Finset.sum_smul, add_smul]

private theorem conjugate_algebra {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (M : Fin 4 → Fin 4 → ℝ) (b : Fin 4 → F →L[ℝ] F) (c : F →L[ℝ] F)
    (p r : ℝ) (hr : p * r = 1) (dr : Fin 4 → ℝ) (ddr : Fin 4 → Fin 4 → ℝ)
    (v : F) (df : Fin 4 → F) (ddf : Fin 4 → Fin 4 → F) :
    -(∑ i : Fin 4, ∑ j : Fin 4, M i j • ddf i j) +
      (∑ k : Fin 4,
        (b k - (p * ∑ i : Fin 4, (M i k + M k i) * dr i) • ContinuousLinearMap.id ℝ F) (df k)) +
      (c + p • ((∑ i : Fin 4, dr i • b i) -
        (∑ i : Fin 4, ∑ j : Fin 4, M i j * ddr i j) • ContinuousLinearMap.id ℝ F)) v =
    p • (-(∑ i : Fin 4, ∑ j : Fin 4,
      M i j • (r • ddf i j + dr i • df j + (dr j • df i + ddr i j • v))) +
      (∑ i : Fin 4, b i (r • df i + dr i • v)) + c (r • v)) := by
  let hess := ∑ i : Fin 4, ∑ j : Fin 4, M i j • ddf i j
  let mixed := ∑ k : Fin 4, (∑ i : Fin 4, (M i k + M k i) * dr i) • df k
  let trace := ∑ i : Fin 4, ∑ j : Fin 4, M i j * ddr i j
  let first := ∑ i : Fin 4, b i (df i)
  let lower0 := ∑ i : Fin 4, dr i • b i (v)
  have hHess :
      (∑ i : Fin 4, ∑ j : Fin 4, M i j • (r • ddf i j + dr i • df j + (dr j • df i + ddr i j • v))) =
        r • hess + mixed + trace • v := by
    have hLead :
        (∑ i : Fin 4, ∑ j : Fin 4, M i j • (r • ddf i j)) = r • hess := by
      simp only [hess, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact smul_comm (M i j) r (ddf i j)
    have hZ :
        (∑ i : Fin 4, ∑ j : Fin 4, M i j • (ddr i j • v)) = trace • v := by
      simp only [trace, smul_smul, Finset.sum_smul]
    simp only [smul_add, Finset.sum_add_distrib]
    rw [hLead, hZ]
    have hm : (∑ i : Fin 4, ∑ j : Fin 4, M i j • (dr i • df j)) +
        (∑ i : Fin 4, ∑ j : Fin 4, M i j • (dr j • df i)) = mixed := cross_weights M dr df
    rw [← hm]
    abel
  have hLow : (∑ i : Fin 4, b i (r • df i + dr i • v)) = r • first + lower0 := by
    simp only [map_add, map_smul, Finset.sum_add_distrib, first, lower0, Finset.smul_sum]
  have hDualLow :
      (∑ k : Fin 4, (b k - (p * ∑ i : Fin 4, (M i k + M k i) * dr i) • ContinuousLinearMap.id ℝ F)
        (df k)) = first - p • mixed := by
    simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply,
      Finset.sum_sub_distrib, first, mixed, Finset.smul_sum, smul_smul]
  have hDualZ :
      (c + p • ((∑ i : Fin 4, dr i • b i) - trace • ContinuousLinearMap.id ℝ F)) v =
        c v + p • (lower0 - trace • v) := by
    simp only [add_apply, sub_apply, smul_apply,
      ContinuousLinearMap.id_apply, sum_apply, lower0]
  change -hess + _ + (c + p • ((∑ i : Fin 4, dr i • b i) - trace • ContinuousLinearMap.id ℝ F)) v =
    p • (-_ + _ + _)
  rw [hDualLow, hDualZ, hHess, hLow, map_smul]
  simp only [smul_add, smul_sub, smul_neg, smul_smul, hr, one_smul]
  abel

run_cmd recordBoundary "ACTUAL_FIRST_SECOND_LEIBNIZ_AND_RECIPROCAL_COEFFICIENT_ALGEBRA"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem the_same_full_cover_operator_has_the_original_reciprocal_weight_and_coefficients : literalOriginalJudgment.{u} := by
  unfold literalOriginalJudgment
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

  intro E J g Aref Dref ad hGeom hWeight hWeightPos s C U dir pc EndA w hw hwPos hwRead
  obtain ⟨gc, B, hB, hMetric, hFields⟩ :=
    OriginalASDWeightedReferenceLaplacianHasItsLiteralFullCoverCoefficients.the_actual_normalized_reference_scalar_laplacian_has_its_same_full_cover_principal_and_lower_fields
      S hGeom hWeight s w hw hwPos hwRead
  refine ⟨gc, B, hB, hMetric, ?_⟩
  intro gram Γ I Bφ lower zero
  obtain ⟨hGram, hPos, hLower, hZero, hOp⟩ := hFields
  refine ⟨hGram, hPos, hLower, hZero, hOp, ?_⟩
  intro V Mat mi r δr δδr lowerDual zeroDual Op Q
  run_tac liftM (recordBoundary "SAME_B1156_METRIC_CONNECTION_AND_PRIMAL_FIELDS")
  have hU : IsOpen U := C.uniformizing_open
  have hr : ContDiffOn ℝ ∞ r U := (hw.inv (fun x hx => (hwPos x hx).ne')).pow 2
  have hInv (i j : Fin 4) : ContDiffOn ℝ ∞ (fun x => mi (gram x) i j) U := by
    apply gram_inverse_entry_smooth (fun i j => (contDiffOn_pi.mp (contDiffOn_pi.mp hGram i)) j)
    intro x hx
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (hPos x hx).isUnit)
  have hδ (i : Fin 4) : ContDiffOn ℝ ∞ (δr i) U := jet_on_smooth hU hr i
  have hδδ (i j : Fin 4) : ContDiffOn ℝ ∞ (δδr i j) U := jet_on_smooth hU (hδ j) i
  have hwSq : ContDiffOn ℝ ∞ (fun x => (w x)^2) U := hw.pow 2
  have hLD (k : Fin 4) : ContDiffOn ℝ ∞ (lowerDual k) U := by
    have hMix : ContDiffOn ℝ ∞
        (fun x => ∑ i : Fin 4, (mi (gram x) i k + mi (gram x) k i) * δr i x) U :=
      ContDiffOn.sum fun i _ => ((hInv i k).add (hInv k i)).mul (hδ i)
    exact (hLower k).sub ((hwSq.mul hMix).smul contDiffOn_const)
  have hZD : ContDiffOn ℝ ∞ zeroDual U := by
    have hA : ContDiffOn ℝ ∞ (fun x => ∑ i : Fin 4, δr i x • lower i x) U :=
      ContDiffOn.sum fun i _ => (hδ i).smul (hLower i)
    have hB' : ContDiffOn ℝ ∞ (fun x => ∑ i : Fin 4, ∑ j : Fin 4, mi (gram x) i j * δδr i j x) U :=
      ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => (hInv i j).mul (hδδ i j)
    exact hZero.add (hwSq.smul (hA.sub (hB'.smul contDiffOn_const)))
  have hConj (f : V → ad) (hf : ContDiffOn ℝ ∞ f U) (x : V) (hx : x ∈ U) :
      Q f x = (w x)^2 • Op lower zero (fun y => r y • f y) x := by
    have hp : (w x)^2 * r x = 1 := by
      change (w x)^2 * ((w x)⁻¹)^2 = 1
      rw [← mul_pow, mul_inv_cancel₀ (hwPos x hx).ne', one_pow]
    let F (y : V) := r y • f y
    change Q f x = (w x)^2 • (-(∑ i : Fin 4, ∑ j : Fin 4, mi (gram x) i j • jet i (jet j F) x) +
      (∑ i : Fin 4, lower i x (jet i F x)) + zero x (F x))
    simp_rw [show ∀ i j, jet i (jet j F) x = _ from fun i j => jet_smul_twice hU hr hf i j hx,
      show ∀ i, jet i F x = _ from fun i => jet_smul_of_smooth hU hr hf i hx]
    exact conjugate_algebra (mi (gram x)) (fun i => lower i x) (zero x)
      ((w x)^2) (r x) hp (fun i => δr i x) (fun i j => δδr i j x) (f x)
      (fun i => jet i f x) (fun i j => jet i (jet j f) x)
  refine ⟨hLD,hZD,hConj,?_,?_⟩
  · intro f hf
    exact ⟨(local_operator_smooth hGram hPos hLD hZD hf).continuousOn,
      local_operator_support gram lowerDual zeroDual f⟩
  · run_tac liftM (recordBoundary "ACTUAL_RECIPROCAL_CHART_CONJUGATION_AND_SUPPORT")
    intro T θ hT hθ hθRead z
    let reciprocal (p : P) := ((S.weight p)⁻¹)^2
    let W : ASDAdjoint.CovariantTensor E 0 := fun p => reciprocal p • T p
    let θ' (y : V) := r y • θ y
    have hRecip : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ reciprocal :=
      (hWeight.inv₀ (fun p => (hWeightPos p).ne')).pow 2
    have hW : CovariantSobolev.SmoothTensor ad W :=
      original_smooth_scalar_mul_tensor E J reciprocal hRecip 0 T hT
    have hθ' : ContDiffOn ℝ ∞ θ' U := hr.smul hθ
    have hθ'Value (a : ASDAdjoint.OffAxisSource (G := G) ν C.chart) :
        θ' a.val = C.fiberIsometry a (W (pc a) 0) := by
      have hEq : r a.val = reciprocal (pc a) := by
        change ((w a.val)⁻¹)^2 = ((S.weight (pc a))⁻¹)^2
        rw [hwRead a]
      change r a.val • θ a.val = C.fiberIsometry a (reciprocal (pc a) • T (pc a) 0)
      rw [hEq, hθRead a, map_smul]
    have hWValue :
        (fun p => S.weight p • W p) = (fun p => (S.weight p)⁻¹ • T p) := by
      funext p
      change S.weight p • ((((S.weight p)⁻¹)^2) • T p) = _
      rw [smul_smul, pow_two, ← mul_assoc, mul_inv_cancel₀ (hWeightPos p).ne', one_mul]
    have hCore :
        C.fiberIsometry z (((S.weight (pc z))⁻¹) •
          scalarNativeDeltaCore E J g Aref Dref (fun p => S.weight p • W p) (pc z) 0) =
          Op lower zero θ' z.val :=
      hOp W θ' hW hθ' hθ'Value z
    have hScale : (w z.val)^2 * (S.weight (pc z))⁻¹ = S.weight (pc z) := by
      rw [hwRead z, pow_two, mul_assoc, mul_inv_cancel₀ (hWeightPos (pc z)).ne', mul_one]
    let q := pc z
    let vW : ASDAdjoint.Fiber E q :=
      scalarNativeDeltaCore E J g Aref Dref (fun p => S.weight p • W p) q 0
    let vT : ASDAdjoint.Fiber E q :=
      scalarNativeDeltaCore E J g Aref Dref (fun p => (S.weight p)⁻¹ • T p) q 0
    have hv : vW = vT := congrArg
      (fun R : ASDAdjoint.CovariantTensor E 0 => scalarNativeDeltaCore E J g Aref Dref R q 0) hWValue
    let φ : ASDAdjoint.Fiber E q ≃ₗᵢ[ℝ] ad := C.fiberIsometry z
    have hScalar (c : ℝ) (v : ASDAdjoint.Fiber E q) : φ (c • v) = c • φ v := φ.map_smul c v
    have hReturn :
        φ (S.weight q • vT) = (w z.val)^2 • φ ((S.weight q)⁻¹ • vW) := by
      rw [hScalar (S.weight q) vT, hScalar ((S.weight q)⁻¹) vW, smul_smul, hScale, hv]
    calc
      _ = (w z.val)^2 •
          C.fiberIsometry z (((S.weight (pc z))⁻¹) •
            scalarNativeDeltaCore E J g Aref Dref (fun p => S.weight p • W p) (pc z) 0) := hReturn
      _ = (w z.val)^2 • Op lower zero θ' z.val := congrArg (fun t : ad => (w z.val)^2 • t) hCore
      _ = Q θ z.val := (hConj θ hθ z.val z.property.1).symm

run_cmd recordBoundary "SOURCE_EOF"
#print axioms the_same_full_cover_operator_has_the_original_reciprocal_weight_and_coefficients

end KnotHolonomy.ProofExecution20261113.OriginalASDSameFullCoverHasItsActualReciprocalWeightCoefficients
