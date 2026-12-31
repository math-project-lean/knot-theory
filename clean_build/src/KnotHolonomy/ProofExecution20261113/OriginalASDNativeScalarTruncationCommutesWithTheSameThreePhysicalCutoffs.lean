import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndAndBodyCutoffsPreserveEveryNativeScalarDomain
import KnotHolonomy.ProofExecution20261113.OriginalASDLocallyFiniteNativeJetPatchesSumInTheSameClosedDomain
import KnotHolonomy.ProofExecution20261113.OriginalASDCompletedNativeTensorsHaveTheirActualFiniteFullCoverWeakCoordinateJets

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarTruncationCommutesWithTheSameThreePhysicalCutoffs

universe u

private def recordBoundary (phase : String) : IO Unit := do
  let stderr ← IO.getStderr
  stderr.putStrLn s!"B1451:{phase}:TIMING_ONLY {← IO.monoMsNow}"
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_a5ac6ce59f96_B1451_BOUNDARIES.log" .append fun out => do
      out.putStrLn s!"B1451:{phase}:TIMING_ONLY {← IO.monoMsNow}"
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

set_option backward.isDefEq.respectTransparency false in
theorem the_actual_scalar_order_truncation_commutes_with_the_same_end_and_body_cutoff_squares :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  let V := Model 4;
  let M := Completion.Ambient disk;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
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
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad →L[ℝ] ad;
  let TanMap := V →L[ℝ] V;
  let adjPreferred := fun a q : P =>
    ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj a).symmL ℝ q);
  let tanFixed := fun a q : P =>
    ((trivializationAt V Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt V Tan q).symmL ℝ q);
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap) (adjPreferred a)) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (tanFixed a)) →
  let μ := S.measure;
  let Core := fun k => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 k;
  let Native := fun k => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 k;
  let Jet := fun k => ASDDomains.JetSpace μ 0 k;
  let coreJet := fun k (s : Core k) => ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 k s;
  let em := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let height := actualCompletedHeight disk;
  let angle := fun t : ℝ => (Real.pi / 2) * Real.smoothTransition (t - 2);
  let χ := fun t : ℝ => Real.sin (angle t);
  let ζ := fun t : ℝ => Real.cos (angle t);
  ContDiff ℝ ∞ χ ∧ ContDiff ℝ ∞ ζ ∧
  (∀ t : ℝ, 0 ≤ χ t ∧ χ t ≤ 1) ∧
  (∀ t : ℝ, 0 ≤ ζ t ∧ ζ t ≤ 1) ∧
  (∀ t : ℝ, t ≤ 2 → χ t = 0 ∧ ζ t = 1) ∧
  (∀ t : ℝ, 3 ≤ t → χ t = 1 ∧ ζ t = 0) ∧
  tsupport χ ⊆ Set.Ioi 1 ∧
  tsupport (deriv χ) ⊆ Set.Icc 2 3 ∧ HasCompactSupport (deriv χ) ∧
  ∃ (endWeight : Bool → M → ℝ) (bodyWeight : M → ℝ),
    (∀ e : Bool, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (endWeight e)) ∧
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ bodyWeight ∧ HasCompactSupport bodyWeight ∧
    (∀ e x, 0 ≤ endWeight e x ∧ endWeight e x ≤ 1) ∧
    (∀ x, 0 ≤ bodyWeight x ∧ bodyWeight x ≤ 1) ∧
    (∀ e (z : UnitS3 × Completion.PositiveTime),
      endWeight e (em e z) = χ z.2.val ∧ endWeight (!e) (em e z) = 0 ∧
      bodyWeight (em e z) = ζ z.2.val) ∧
    (∀ (x : M), x ∉ Set.range (em false) ∪ Set.range (em true) →
      bodyWeight x = 1 ∧ ∀ e, endWeight e x = 0) ∧
    (∀ (x : M), bodyWeight x ^ 2 + (endWeight false x)^2 + (endWeight true x)^2 = 1) ∧
    tsupport bodyWeight ⊆ {x : M | height x ≤ 3} ∧
    (∀ e, tsupport (endWeight e) ⊆ actualFarAmbient disk e 2) ∧
    ∀ (k l : ℕ) (hkl : k ≤ l) (Xk : Submodule ℝ (Jet k)) (Xl : Submodule ℝ (Jet l)),
      (Xk : Set (Jet k)) = Native k → (Xl : Set (Jet l)) = Native l →
      let i := Fin.castLE (Nat.succ_le_succ hkl);
      let Scalar := ASDAdjoint.CovariantTensor E 0;
      let Rep := fun n (x : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 0 n) (f : Scalar) =>
        ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 0 n S.weight x f;
      ∃ (T : Xl →L[ℝ] Xk) (endLow : Bool → Xk →L[ℝ] Xk) (bodyLow : Xk →L[ℝ] Xk)
        (endHigh : Bool → Xl →L[ℝ] Xl) (bodyHigh : Xl →L[ℝ] Xl),
        ‖T‖ ≤ 1 ∧ (∀ (x : Xl) (j : Fin (k+1)), (T x).val.ofLp j = x.val.ofLp (i j)) ∧
        (∀ (x : Xl) (f : Scalar)
          (low : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 0 k)
          (high : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 0 l),
          low.val = (T x).val → high.val = x.val → (Rep k low f ↔ Rep l high f)) ∧
        (∀ (a : Core l) (x : Xl), x.val = coreJet l a →
          ∃ b : Core k, b.val.val = a.val.val ∧ (T x).val = coreJet k b) ∧
        let Correct := fun n (X : Submodule ℝ (Jet n)) (c : P → ℝ) (L : X →L[ℝ] X) =>
          ∀ (a : Core n) (x : X), x.val = coreJet n a →
            ∃ b : Core n, b.val.val = (fun p : P => c p • a.val.val p) ∧ (L x).val = coreJet n b;
        (∀ e, Correct k Xk (fun p => endWeight e p.val) (endLow e) ∧
          Correct l Xl (fun p => endWeight e p.val) (endHigh e)) ∧
        Correct k Xk (fun p => bodyWeight p.val) bodyLow ∧ Correct l Xl (fun p => bodyWeight p.val) bodyHigh ∧
        (∀ e, T.comp (endHigh e) = (endLow e).comp T) ∧ T.comp bodyHigh = bodyLow.comp T ∧
        (∀ e, T.comp ((endHigh e).comp (endHigh e)) = ((endLow e).comp (endLow e)).comp T) ∧
        T.comp (bodyHigh.comp bodyHigh) = (bodyLow.comp bodyLow).comp T ∧
        bodyLow.comp bodyLow + (endLow false).comp (endLow false) + (endLow true).comp (endLow true) = ContinuousLinearMap.id ℝ Xk ∧
        bodyHigh.comp bodyHigh + (endHigh false).comp (endHigh false) + (endHigh true).comp (endHigh true) = ContinuousLinearMap.id ℝ Xl := by
  intro K disk ν omega S G P V M
  let _ := G.ambientT2
  let _ := G.ambientSecondCountable
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : MeasurableSpace P := borel P
  intro E J g Aref Dref ad hGeom Adj Tan AdjMap TanMap adjPreferred tanFixed
    hAdj hTan μ Core Native Jet coreJet em height angle χ ζ
  classical
  obtain ⟨hχ,hζ,hχRange,hζRange,hLow,hHigh,hχSupp,hDerivSupp,hDerivCompact,
    endWeight,bodyWeight,hEndSmooth,hBodySmooth,hBodyCompact,hEndRange,hBodyRange,hAtEnd,
    hOutside,hSquares,hBodySupp,hEndSupp,hCut⟩ :=
    OriginalASDPhysicalEndAndBodyCutoffsPreserveEveryNativeScalarDomain.the_same_original_end_and_body_square_cutoffs_preserve_every_native_scalar_jet_domain
      S hGeom hAdj hTan
  refine ⟨hχ,hζ,hχRange,hζRange,hLow,hHigh,hχSupp,hDerivSupp,hDerivCompact,
    endWeight,bodyWeight,hEndSmooth,hBodySmooth,hBodyCompact,hEndRange,hBodyRange,hAtEnd,
    hOutside,hSquares,hBodySupp,hEndSupp,?_⟩
  intro k l hkl Xk Xl hk hl i Scalar Rep
  let index : Fin (k+1) ↪ Fin (l+1) := ⟨i, by
    intro a b hab
    have hv := congrArg (fun j : Fin (l + 1) => j.val) hab
    change a.val = b.val at hv
    exact Fin.ext hv⟩
  let project : Jet l →ₗ[ℝ] Jet k :=
    { toFun := fun x => WithLp.toLp 2 fun j => x.ofLp (i j)
      map_add' := by intro x y; apply PiLp.ext; intro j; rfl
      map_smul' := by intro c x; apply PiLp.ext; intro j; rfl }
  have hNorm (x : Jet l) : ‖project x‖ ≤ ‖x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    calc
      ‖project x‖^2 = ∑ j : Fin (k+1), ‖x.ofLp (i j)‖^2 := PiLp.norm_sq_eq_of_L2 _ _
      _ = ∑ j ∈ Finset.univ.map index, ‖x.ofLp j‖^2 := by
        rw [Finset.sum_map]
        rfl
      _ ≤ ∑ j : Fin (l+1), ‖x.ofLp j‖^2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => sq_nonneg _
      _ = ‖x‖^2 := (PiLp.norm_sq_eq_of_L2 _ _).symm
  let projectL : Jet l →L[ℝ] Jet k := project.mkContinuous 1 fun x => by
    simpa only [one_mul] using hNorm x
  let down (a : Core l) : Core k :=
    ⟨⟨a.val.val, a.val.property.1, fun j => a.val.property.2 (i j)⟩, a.property⟩
  have hProjectCore (a : Core l) : projectL (coreJet l a) = coreJet k (down a) := rfl
  have hMap (x : Xl) : projectL x.val ∈ Xk := by
    have hClosedK : IsClosed (Xk : Set (Jet k)) := by
      rw [hk]
      exact isClosed_closure
    have hSubset : Set.range (coreJet l) ⊆ projectL ⁻¹' (Xk : Set (Jet k)) := by
      rintro _ ⟨a,rfl⟩
      change projectL (coreJet l a) ∈ (Xk : Set (Jet k))
      rw [hProjectCore,hk]
      exact subset_closure ⟨down a,rfl⟩
    have hx : x.val ∈ closure (Set.range (coreJet l)) := by
      change x.val ∈ Native l
      rw [← hl]
      exact x.property
    exact closure_minimal hSubset (hClosedK.preimage projectL.continuous) hx
  let T : Xl →L[ℝ] Xk := (projectL.comp Xl.subtypeL).codRestrict Xk hMap
  have hTnorm : ‖T‖ ≤ 1 := T.opNorm_le_bound zero_le_one fun x => by
    change ‖project x.val‖ ≤ 1 * ‖x.val‖
    exact (hNorm x.val).trans_eq (one_mul _).symm
  have hSlot (x : Xl) (j : Fin (k+1)) : (T x).val.ofLp j = x.val.ofLp (i j) := rfl
  have hRep (x : Xl) (f : Scalar)
      (low : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 0 k)
      (high : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 0 l)
      (hlo : low.val = (T x).val) (hhi : high.val = x.val) : Rep k low f ↔ Rep l high f := by
    have hZero : low.val.ofLp 0 = high.val.ofLp 0 := by
      rw [hlo,hhi]
      exact hSlot x 0
    dsimp only [Rep, ASDDomains.PhysicalRealization, ASDDomains.zeroJet]
    rw [hZero]
  run_tac liftM (recordBoundary "SAME_DEPENDENT_NATIVE_JET_RESTRICTION")
  let inc (a : Core l) : Xl := ⟨coreJet l a,by
    change coreJet l a ∈ (Xl : Set (Jet l))
    rw [hl]
    exact subset_closure ⟨a,rfl⟩⟩
  have hDense : DenseRange inc := by
    intro x
    rw [closure_subtype]
    have hRange : Subtype.val '' Set.range inc = Set.range (coreJet l) := by
      ext z
      constructor
      · rintro ⟨q,⟨a,rfl⟩,he⟩
        exact ⟨a,he⟩
      · rintro ⟨a,rfl⟩
        exact ⟨inc a,⟨a,rfl⟩,rfl⟩
    rw [hRange]
    change x.val ∈ Native l
    rw [← hl]
    exact x.property
  obtain ⟨endLow,bodyLow,_,_,_,_,hSqLow,_,_,hLowCore⟩ := hCut k Xk hk
  obtain ⟨endHigh,bodyHigh,_,_,_,_,hSqHigh,_,_,hHighCore⟩ := hCut l Xl hl
  let Correct := fun n (X : Submodule ℝ (Jet n)) (c : P → ℝ) (L : X →L[ℝ] X) =>
    ∀ (a : Core n) (x : X), x.val = coreJet n a →
      ∃ b : Core n, b.val.val = (fun p : P => c p • a.val.val p) ∧ (L x).val = coreJet n b
  have hEndLow (e : Bool) : Correct k Xk (fun p => endWeight e p.val) (endLow e) := by
    intro a x hx
    obtain ⟨b,_,hb,_,hxb,_,_,_⟩ := (hLowCore a x hx).1 e
    exact ⟨b,hb,hxb⟩
  have hEndHigh (e : Bool) : Correct l Xl (fun p => endWeight e p.val) (endHigh e) := by
    intro a x hx
    obtain ⟨b,_,hb,_,hxb,_,_,_⟩ := (hHighCore a x hx).1 e
    exact ⟨b,hb,hxb⟩
  have hBodyLow : Correct k Xk (fun p => bodyWeight p.val) bodyLow := by
    intro a x hx
    obtain ⟨b,_,hb,_,hxb,_,_⟩ := (hLowCore a x hx).2
    exact ⟨b,hb,hxb⟩
  have hBodyHigh : Correct l Xl (fun p => bodyWeight p.val) bodyHigh := by
    intro a x hx
    obtain ⟨b,_,hb,_,hxb,_,_⟩ := (hHighCore a x hx).2
    exact ⟨b,hb,hxb⟩
  have commute (L : Xk →L[ℝ] Xk) (H : Xl →L[ℝ] Xl) (c : P → ℝ)
      (hL : Correct k Xk c L) (hH : Correct l Xl c H) : T.comp H = L.comp T := by
    apply ContinuousLinearMap.ext
    intro x
    have hCore : Set.range inc ⊆ {z | T (H z) = L (T z)} := by
      rintro _ ⟨a,rfl⟩
      have hTa : (T (inc a)).val = coreJet k (down a) := hProjectCore a
      obtain ⟨b,hb,hHb⟩ := hH a (inc a) rfl
      obtain ⟨p,hp,hLp⟩ := hL (down a) (T (inc a)) hTa
      have hSame : down b = p := Subtype.ext (Subtype.ext (hb.trans hp.symm))
      apply Subtype.ext
      change projectL (H (inc a)).val = (L (T (inc a))).val
      rw [hHb,hProjectCore,hSame,hLp]
    have hClosed : IsClosed {z | T (H z) = L (T z)} :=
      isClosed_eq (T.continuous.comp H.continuous) (L.continuous.comp T.continuous)
    exact closure_minimal hCore hClosed (hDense x)
  have hEndComm (e : Bool) : T.comp (endHigh e) = (endLow e).comp T := commute _ _ _ (hEndLow e) (hEndHigh e)
  have hBodyComm : T.comp bodyHigh = bodyLow.comp T := commute _ _ _ hBodyLow hBodyHigh
  have square_commute (L : Xk →L[ℝ] Xk) (H : Xl →L[ℝ] Xl)
      (hc : T.comp H = L.comp T) : T.comp (H.comp H) = (L.comp L).comp T := by
    have hpoint (a : Xl) : T (H a) = L (T a) := DFunLike.congr_fun hc a
    apply ContinuousLinearMap.ext
    intro a
    change T (H (H a)) = L (L (T a))
    rw [hpoint (H a),hpoint a]
  run_tac liftM (recordBoundary "SAME_THREE_FIRST_CUTOFFS_AND_SQUARES")
  refine ⟨T,endLow,bodyLow,endHigh,bodyHigh,hTnorm,hSlot,hRep,?_,?_⟩
  · intro a x hx
    refine ⟨down a,rfl,?_⟩
    change projectL x.val = coreJet k (down a)
    rw [hx,hProjectCore]
  · exact ⟨fun e => ⟨hEndLow e,hEndHigh e⟩, hBodyLow,hBodyHigh,hEndComm,hBodyComm,
      fun e => square_commute _ _ (hEndComm e),square_commute _ _ hBodyComm,hSqLow,hSqHigh⟩

run_cmd recordBoundary "SOURCE_EOF"
#print axioms the_actual_scalar_order_truncation_commutes_with_the_same_end_and_body_cutoff_squares

end KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarTruncationCommutesWithTheSameThreePhysicalCutoffs
