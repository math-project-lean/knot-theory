import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientEndAdjointGeometry
import KnotHolonomy.ProofExecution20261113.HermitianLocalUnitaryFrame

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDNativeAdjointConnectionPreservesItsActualInnerProduct

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1035:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_d78a2aaee131_B1035_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B1035" then
    IO.FS.withFile "B1035_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"


private def halfReal : ℂ →L[ℝ] ℝ := (1 / 2 : ℝ) • Complex.reCLM

private theorem frobenius_eq_basis_pairing
    {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [CompleteSpace V]
    (b : OrthonormalBasis (Fin 2) ℂ V) (T W : ASDAdjoint.AdjointFiber V) :
    inner ℝ T W =
      halfReal (∑ j, inner ℂ (ASDAdjoint.AdjointFiber.toEnd V T (b j))
        (ASDAdjoint.AdjointFiber.toEnd V W (b j))) := by
  change inner ℝ T.val W.val = _
  rw [real_inner_eq_re_inner (𝕜 := ℂ), ASDAdjoint.FrobeniusEnd.inner_eq_trace,
    LinearMap.trace_eq_sum_inner _ b]
  have hs :
      (∑ j, inner ℂ (b j)
        ((ASDAdjoint.FrobeniusEnd.toEnd V T.val).adjoint
          (ASDAdjoint.FrobeniusEnd.toEnd V W.val (b j)))) =
      ∑ j, inner ℂ (ASDAdjoint.AdjointFiber.toEnd V T (b j))
        (ASDAdjoint.AdjointFiber.toEnd V W (b j)) := by
    apply Finset.sum_congr rfl
    intro j _
    exact ContinuousLinearMap.adjoint_inner_right _ _ _
  change ((1 / 2 : ℂ) * (∑ j, inner ℂ (b j)
    ((ASDAdjoint.FrobeniusEnd.toEnd V T.val).adjoint
      (ASDAdjoint.FrobeniusEnd.toEnd V W.val (b j))))).re = _
  rw [hs]
  norm_num [halfReal, Complex.mul_re, Complex.div_re, Complex.div_im]

private theorem skew_basis_terms_cancel
    {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (b : OrthonormalBasis (Fin 2) ℂ V)
    (c : Fin 2 → V) (T W : V →L[ℂ] V)
    (hc : ∀ i j, inner ℂ (c i) (b j) + inner ℂ (b i) (c j) = 0) :
    (∑ j, (inner ℂ (T (c j)) (W (b j)) + inner ℂ (T (b j)) (W (c j)))) = 0 := by
  let C (i j : Fin 2) := inner ℂ (b i) (c j)
  let M (i j : Fin 2) := inner ℂ (T (b i)) (W (b j))
  have hC (i j : Fin 2) : (starRingEnd ℂ) (C i j) + C j i = 0 := by
    simpa only [C, inner_conj_symm] using hc j i
  have hLeft (j : Fin 2) :
      inner ℂ (T (c j)) (W (b j)) = ∑ i, (starRingEnd ℂ) (C i j) * M i j := by
    calc
      _ = inner ℂ (T (∑ i, C i j • b i)) (W (b j)) :=
        congrArg (fun x => inner ℂ (T x) (W (b j))) (b.sum_repr' (c j)).symm
      _ = _ := by simp only [map_sum, map_smul, sum_inner, inner_smul_left, M]
  have hRight (j : Fin 2) :
      inner ℂ (T (b j)) (W (c j)) = ∑ i, C i j * M j i := by
    calc
      _ = inner ℂ (T (b j)) (W (∑ i, C i j • b i)) :=
        congrArg (fun x => inner ℂ (T (b j)) (W x)) (b.sum_repr' (c j)).symm
      _ = _ := by simp only [map_sum, map_smul, inner_sum, inner_smul_right, M]
  calc
    _ = (∑ j, ∑ i, (starRingEnd ℂ) (C i j) * M i j) +
        ∑ j, ∑ i, C i j * M j i := by simp only [Finset.sum_add_distrib, hLeft, hRight]
    _ = (∑ j, ∑ i, (starRingEnd ℂ) (C i j) * M i j) +
        ∑ j, ∑ i, C j i * M i j := by
      exact congrArg (_ + ·) (Finset.sum_comm (f := fun j i : Fin 2 => C i j * M j i))
    _ = 0 := by
      simp only [← Finset.sum_add_distrib, ← add_mul, hC, zero_mul, Finset.sum_const_zero]

run_cmd recordBoundary "LITERAL_FROBENIUS_TRACE_AND_SKEW_HERMITIAN_CANCELLATION"

private theorem mvfderiv_equal_of_local_equality
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : M → F} {q : M} (h : f =ᶠ[𝓝 q] g) :
    mvfderiv (𝓡 4) f q = mvfderiv (𝓡 4) g q := by
  have he := h.mfderiv_eq (I := 𝓡 4) (I' := 𝓘(ℝ,F))
  ext v
  exact DFunLike.congr_fun he v


set_option linter.unusedTactic false in
set_option linter.style.haveILetI false in
theorem same_original_unitary_connection_derives_the_actual_adjoint_frobenius_pairing :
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
  let E := S.bundle;
  let J := S.adjoint;
  ∀ (A : ASDConfiguration.SmoothSU2Connection E)
    (DA : ASDAdjoint.NativeAdjointConnection E J A.val.val)
    (T W : ASDAdjoint.Section E),
    ASDAdjoint.SmoothSection E J T → ASDAdjoint.SmoothSection E J W →
    let pairing := fun q : P => inner ℝ (T q) (W q);
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ pairing ∧
    ∀ (q : P) (v : TangentSpace (𝓡 4) q),
      mvfderiv (𝓡 4) pairing q v = inner ℝ (DA.val T q v) (W q) +
        inner ℝ (T q) (DA.val W q v) := by
  classical
  intro K disk ν omega S G P
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.ambientT2
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  let : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  intro E J A DA T W hT hW pairing
  let := E.bundle.normedFiber
  let := E.bundle.hermitianFiber
  let := E.bundle.realNormedFiber
  let := E.bundle.scalarTower
  let := E.bundle.totalTopology
  let := E.bundle.fiberBundle
  let := E.bundle.complexVectorBundle
  let := E.bundle.realVectorBundle
  let := E.bundle.smoothVectorBundle
  let := E.fiberBundle
  let := E.realVectorBundle
  let inc : ContMDiffMap (𝓡 4) (𝓡 4) P (Completion.Ambient disk) ∞ :=
    ⟨Subtype.val,contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen)⟩
  let : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    ContMDiffVectorBundle.pullback SU2Model E.AmbientFiber (𝓡 4) inc
  let D := A.val.val
  let bStd := EuclideanSpace.basisFun (Fin 2) ℂ
  have hLocal (q : P) : ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ pairing q ∧
      ∀ v : TangentSpace (𝓡 4) q,
        mvfderiv (𝓡 4) pairing q v = inner ℝ (DA.val T q v) (W q) +
          inner ℝ (T q) (DA.val W q v) := by
    obtain ⟨U,hU,hq,F,hForward,hInverse⟩ :=
      KnotHolonomy.ProofExecution20261113.HermitianLocalUnitaryFrame.localUnitaryFrames_exist E q.val
    let V : Set P := Subtype.val ⁻¹' U
    have hV : IsOpen V := hU.preimage continuous_subtype_val
    have hqV : q ∈ V := hq
    let b (p : P) : OrthonormalBasis (Fin 2) ℂ (E.Fiber p) := bStd.map (F p.val).symm
    have hInv (j : Fin 2) :
        ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
          (fun p : P => (⟨p,b p j⟩ : TotalSpace SU2Model E.Fiber)) V := by
      intro p hp
      apply ContMDiffAt.contMDiffWithinAt
      let e := trivializationAt SU2Model E.AmbientFiber p.val
      letI : MemTrivializationAtlas (e.pullback (FramedLine.complementInclusion G)) :=
        ⟨⟨e,inferInstance,rfl⟩⟩
      have he : p.val ∈ e.baseSet :=
        mem_baseSet_trivializationAt SU2Model E.AmbientFiber p.val
      have hp' : (p.val,bStd j) ∈ U ×ˢ (univ : Set SU2Model) := ⟨hp,mem_univ _⟩
      have hf := (hInverse _ hp').contMDiffAt ((hU.prod isOpen_univ).mem_nhds hp')
      have hmap : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
          (fun x : P => (⟨x.val,b x j⟩ : TotalSpace SU2Model E.AmbientFiber)) p :=
        hf.comp p (inc.contMDiff.contMDiffAt.prodMk contMDiffAt_const)
      have hSource : (⟨p.val,b p j⟩ : TotalSpace SU2Model E.AmbientFiber) ∈ e.source :=
        e.mem_source.mpr he
      have hcoord := (e.contMDiffOn (IB := 𝓡 4) (n := ∞) _ hSource).contMDiffAt
        (e.open_source.mem_nhds hSource)
      exact ((e.pullback (FramedLine.complementInclusion G)).contMDiffAt_section_iff
        (IB := 𝓡 4) he).mpr (hcoord.comp p hmap).snd
    obtain ⟨β, _, hβ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 4) q).mem_iff.mp
      (hV.mem_nhds hqV)
    let s (j : Fin 2) : ASDConfiguration.Section E := fun p => β p • b p j
    have hs (j : Fin 2) : ASDConfiguration.SmoothSection E (s j) :=
      β.contMDiff.contMDiffOn.smul_section_of_tsupport hV hβ (hInv j)
    have hGerm : ∀ᶠ p in 𝓝 q, ∀ j, s j p = b p j := by
      filter_upwards [β.eventuallyEq_one] with p hp
      intro j
      change β p • b p j = b p j
      have hb : β p = 1 := hp
      exact (congrArg (fun x : ℝ => x • b p j) hb).trans (one_smul ℝ _)
    have hAt : ∀ j, s j q = b q j := Filter.Eventually.self_of_nhds hGerm
    run_tac liftM (recordBoundary "ACTUAL_COMMON_UNITARY_FRAME_GERM")
    have hCoord (σ : ASDConfiguration.Section E) (hσ : ASDConfiguration.SmoothSection E σ) :
        ContMDiffAt (𝓡 4) 𝓘(ℝ,SU2Model) ∞ (fun p : P => F p.val (σ p)) q := by
      let e := trivializationAt SU2Model E.AmbientFiber q.val
      letI : MemTrivializationAtlas (e.pullback (FramedLine.complementInclusion G)) :=
        ⟨⟨e,inferInstance,rfl⟩⟩
      have he : q.val ∈ e.baseSet :=
        mem_baseSet_trivializationAt SU2Model E.AmbientFiber q.val
      have hσ' : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
          (fun p : P => (⟨p,σ p⟩ : TotalSpace SU2Model E.Fiber)) q :=
        (show ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞ _ from hσ).contMDiffAt
      have hCoordinates := ((e.pullback (FramedLine.complementInclusion G)).contMDiffAt_section_iff
        (IB := 𝓡 4) he).mp hσ'
      have hlift : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
          (fun p : P => (⟨p.val,σ p⟩ : TotalSpace SU2Model E.AmbientFiber)) q := by
        apply (e.contMDiffAt_iff (e.mem_source.mpr he)).mpr
        exact ⟨inc.contMDiff.contMDiffAt,hCoordinates⟩
      let pre : Set (TotalSpace SU2Model E.AmbientFiber) := TotalSpace.proj ⁻¹' U
      have hpre : IsOpen pre := hU.preimage (FiberBundle.continuous_proj SU2Model E.AmbientFiber)
      have hqp : (⟨q.val,σ q⟩ : TotalSpace SU2Model E.AmbientFiber) ∈ pre := hq
      have hf := (hForward _ hqp).contMDiffAt (hpre.mem_nhds hqp)
      exact (hf.comp q hlift).snd
    let ev (L : ASDAdjoint.Section E) (j : Fin 2) : ASDConfiguration.Section E :=
      fun p => ASDAdjoint.AdjointFiber.toEnd _ (L p) (s j p)
    have hEv (L : ASDAdjoint.Section E) (hL : ASDAdjoint.SmoothSection E J L) (j : Fin 2) :
        ASDConfiguration.SmoothSection E (ev L j) :=
      original_actual_smooth_adjoint_evaluation_on_original_section E J L (s j) hL (hs j)
    let f (j : Fin 2) : P → ℂ := fun p => E.Hermitian p (ev T j p) (ev W j p)
    have hf (j : Fin 2) : ContMDiffAt (𝓡 4) 𝓘(ℝ,ℂ) ∞ (f j) q := by
      have hM : ContMDiff ((𝓘(ℝ, SU2Model)).prod 𝓘(ℝ, SU2Model)) 𝓘(ℝ,ℂ) ∞
          (fun z : SU2Model × SU2Model => inner ℂ z.1 z.2) := by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact (contDiff_inner (𝕜 := ℂ) (E := SU2Model) (n := ∞)).contMDiff
      have h := hM.contMDiffAt.comp q ((hCoord (ev T j) (hEv T hT j)).prodMk
        (hCoord (ev W j) (hEv W hW j)))
      apply h.congr_of_eventuallyEq
      exact Eventually.of_forall fun p => ((F p.val).inner_map_map (ev T j p) (ev W j p)).symm
    let fsum : P → ℂ := fun p => ∑ j, f j p
    have hsum : ContMDiffAt (𝓡 4) 𝓘(ℝ,ℂ) ∞ fsum q :=
      contMDiffAt_finsetSum fun j _ => hf j
    have hPair : pairing =ᶠ[𝓝 q] halfReal ∘ fsum := by
      filter_upwards [hGerm] with p hp
      change inner ℝ (T p) (W p) = halfReal (∑ j, E.Hermitian p (ev T j p) (ev W j p))
      have he := frobenius_eq_basis_pairing (b p) (T p) (W p)
      rw [he]
      apply congrArg halfReal
      apply Finset.sum_congr rfl
      intro j _
      change inner ℂ (ASDAdjoint.AdjointFiber.toEnd _ (T p) (b p j))
          (ASDAdjoint.AdjointFiber.toEnd _ (W p) (b p j)) =
        inner ℂ (ASDAdjoint.AdjointFiber.toEnd _ (T p) (s j p))
          (ASDAdjoint.AdjointFiber.toEnd _ (W p) (s j p))
      rw [hp j]
    refine ⟨(halfReal.contMDiffAt.comp q hsum).congr_of_eventuallyEq hPair,?_⟩
    intro v
    let c (j : Fin 2) := D (s j) q v
    have hSkew (i j : Fin 2) :
        inner ℂ (c i) (b q j) + inner ℂ (b q i) (c j) = 0 := by
      let g : P → ℂ := fun p => E.Hermitian p (s i p) (s j p)
      have hconst : g =ᶠ[𝓝 q] fun _ => inner ℂ (bStd i) (bStd j) := by
        filter_upwards [hGerm] with p hp
        change inner ℂ (s i p) (s j p) = inner ℂ (bStd i) (bStd j)
        rw [hp i,hp j]
        exact ((F p.val).symm.inner_map_map _ _)
      have hZero : mvfderiv (𝓡 4) g q v = 0 := by
        rw [mvfderiv_equal_of_local_equality hconst, mvfderiv_const]
        rfl
      have h := A.property.2.1 (s i) (s j) (hs i) (hs j) q v
      change mvfderiv (𝓡 4) g q v = inner ℂ (c i) (s j q) + inner ℂ (s i q) (c j) at h
      rw [hAt i,hAt j] at h
      exact h.symm.trans hZero
    let toEnd := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q)
    have hDA (L : ASDAdjoint.Section E) (hL : ASDAdjoint.SmoothSection E J L) (j : Fin 2) :
        D (ev L j) q v = toEnd (DA.val L q v) (b q j) + toEnd (L q) (c j) := by
      have hh := DA.property.2 L (s j) hL (hs j) q v
      change toEnd (DA.val L q v) (s j q) = D (ev L j) q v - toEnd (L q) (c j) at hh
      rw [hAt j] at hh
      exact sub_eq_iff_eq_add.mp hh.symm
    let good (j : Fin 2) : ℂ :=
      inner ℂ (toEnd (DA.val T q v) (b q j)) (toEnd (W q) (b q j)) +
      inner ℂ (toEnd (T q) (b q j)) (toEnd (DA.val W q v) (b q j))
    let extra (j : Fin 2) : ℂ :=
      inner ℂ (toEnd (T q) (c j)) (toEnd (W q) (b q j)) +
      inner ℂ (toEnd (T q) (b q j)) (toEnd (W q) (c j))
    have hOne (j : Fin 2) : mvfderiv (𝓡 4) (f j) q v = good j + extra j := by
      have h := A.property.2.1 (ev T j) (ev W j) (hEv T hT j) (hEv W hW j) q v
      change mvfderiv (𝓡 4) (f j) q v =
        inner ℂ (D (ev T j) q v) (toEnd (W q) (s j q)) +
          inner ℂ (toEnd (T q) (s j q)) (D (ev W j) q v) at h
      rw [hDA T hT j,hDA W hW j,hAt j] at h
      rw [h]
      simp only [good, extra, inner_add_left, inner_add_right]
      abel
    have hCancel : (∑ j, extra j) = 0 :=
      skew_basis_terms_cancel (b q) c (toEnd (T q)) (toEnd (W q)) hSkew
    have hDerivative : mvfderiv (𝓡 4) fsum q v = ∑ j, good j := by
      have he : fsum = f 0 + f 1 := by
        funext p
        simp only [fsum,Fin.sum_univ_two,Pi.add_apply]
      have hd (j : Fin 2) : MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℂ) (f j) q :=
        (hf j).mdifferentiableAt (by simp)
      rw [he,mvfderiv_add (hd 0) (hd 1)]
      change mvfderiv (𝓡 4) (f 0) q v + mvfderiv (𝓡 4) (f 1) q v = _
      rw [hOne 0,hOne 1,Fin.sum_univ_two]
      have hc : extra 0 + extra 1 = 0 := by simpa only [Fin.sum_univ_two] using hCancel
      calc
        _ = good 0 + good 1 + (extra 0 + extra 1) := by abel
        _ = _ := by rw [hc,add_zero]
    run_tac liftM (recordBoundary "ACTUAL_DA_HERMITIAN_RULE_AND_FINITE_CANCELLATION")
    have hHalfDiff : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) halfReal (fsum q) :=
      (halfReal.hasFDerivAt (x := fsum q)).hasMFDerivAt.mdifferentiableAt
    have hHalf : mvfderiv 𝓘(ℝ,ℂ) halfReal (fsum q) = halfReal :=
      (halfReal.hasFDerivAt (x := fsum q)).hasMFDerivAt.mfderiv
    calc
      _ = mvfderiv (𝓡 4) (halfReal ∘ fsum) q v :=
        DFunLike.congr_fun (mvfderiv_equal_of_local_equality hPair) v
      _ = halfReal (mvfderiv (𝓡 4) fsum q v) := by
        rw [mvfderiv_comp q hHalfDiff (hsum.mdifferentiableAt (by simp)), hHalf]
        rfl
      _ = halfReal (∑ j, good j) := congrArg halfReal hDerivative
      _ = _ := by
        simp only [good, Finset.sum_add_distrib, map_add]
        exact congrArg₂ (· + ·) (frobenius_eq_basis_pairing (b q) (DA.val T q v) (W q)).symm
          (frobenius_eq_basis_pairing (b q) (T q) (DA.val W q v)).symm
  exact ⟨fun q => (hLocal q).1, fun q => (hLocal q).2⟩


run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDNativeAdjointConnectionPreservesItsActualInnerProduct
