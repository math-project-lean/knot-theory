import KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedFunctionsHaveTheirActualSmoothEndJets

noncomputable section
open Set Function MeasureTheory Filter ContinuousLinearMap KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff MeasureTheory ENNReal InnerProductSpace BigOperators Matrix.Norms.Elementwise Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 16000000

open KnotHolonomy.FullContracts20261013.ASDSectors

open Bundle Manifold KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped Manifold
namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualNormalizedPatchHasItsLocalSmoothEndJetRead
universe u

def expectedType : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := ASDGeometry.Complement G;
  let E := S.bundle;
  let H := S.endGeometry;
  let V := SU2Model;
  let X := ASDWeightedGauge.EndModel;
  let Y := ASDWeightedGauge.EndFiber E;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  letI : ∀ q : M, NormedAddCommGroup (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q;
  letI : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q;
  letI : ∀ q : M, NormedSpace ℝ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q;
  letI : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower E q;
  letI : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional E q;
  letI : ∀ q : M, CompleteSpace (E.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace E q;
  letI := Classical.propDecidable;
  let Z := Model 4;
  let g := S.metricData.metric;
  let A := S.reference.val.val;
  let DE := S.nativeEnd;
  let b := ASDWeightedGauge.endCoefficientBasis;
  let bdim := ASDWeightedGauge.endCoefficientDimension;
  let Tensor := CovariantSobolev.Tensor (n := 4) (V := Y);
  let Word := fun k : ℕ => Fin k → Fin 4;
  let empty : Word 0 := fun j => Fin.elim0 j;
  let rankEq : ∀ k : ℕ, CovariantSobolev.tensorRank 0 k = k := fun k =>
    Nat.rec (motive := fun n => CovariantSobolev.tensorRank 0 n = n)
      rfl (fun n ih => congrArg Nat.succ ih) k;
  let d := fun i : Fin 4 =>
    letI : DecidableEq (Fin 4) := instDecidableEqFin 4;
    EuclideanSpace.single i (1 : ℝ);
  let ofOp := (ASDAdjoint.FrobeniusEnd.operatorEquiv V).symm;
  let Agreement := fun (O : Set Z)
      (read : ∀ k : ℕ, Tensor k → Word k → Z → X)
      (C : Fin 4 → Z → X →L[ℝ] X) (Γ : Z → Fin 4 → Fin 4 → Fin 4 → ℝ) =>
    ∀ (a : Tensor 0) (ha : CovariantSobolev.SmoothTensor X a)
      (f : Z → X), ContDiffOn ℝ ∞ f O →
      (∀ z ∈ O, f z = read 0 a empty z) →
    ∀ (F : Z → X) (T : Set Z),
      IsOpen T → T ⊆ O → Set.EqOn F f T →
    ∀ (D : ∀ k : ℕ, (Z → X) → Word k → Z → X),
      (∀ v, D 0 v empty = v) →
      (∀ k v i (w : Word k) z,
        letI : DecidableEq (Fin k) := instDecidableEqFin k
        D (k+1) v (Fin.cons i w) z =
          fderiv ℝ (D k v w) z (d i) + C i z (D k v w z) -
            ∑ l : Fin k, ∑ j : Fin 4, Γ z i (w l) j • D k v (Function.update w l j) z) →
    ∀ k (w : Word k) z, z ∈ T →
      let k' := CovariantSobolev.tensorRank 0 k;
      let B := EndHigherCovariantJets.smoothEndJetTensor E H g A DE a ha k;
      D k F w z = read k' B (fun j => w (Fin.cast (rankEq k) j)) z;
  0 < ν →
  (∀ (a : M),
    let c := extChartAt (𝓡 4) a;
    let coord := fun z : Z => c a + z;
    let q := fun z : Z => c.symm (coord z);
    let O := coord ⁻¹' CovariantWeakSobolev.chartDomain (n := 4) X (V := Y) a;
    let read := fun (k : ℕ) (B : Tensor k) (w : Word k) (z : Z) =>
      (trivializationAt X Y a).continuousLinearMapAt ℝ (q z)
        (B (q z) (fun j => KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame a (coord z) (w j)));
    ∀ (C : Fin 4 → Z → X →L[ℝ] X),
      (∀ i z (x : X), C i z x = ∑ out : Fin bdim, (∑ j : Fin bdim,
        CovariantWeakSobolev.connectionCoefficient X DE.val b a i out j (coord z) *
          b.repr x j) • b out) →
    let Γ := fun (z : Z) (i j l : Fin 4) => CovariantSobolev.christoffel g a (coord z) l i j;
    Agreement O read C Γ) ∧
  ∀ (s : Completion.Surface disk),
    let Ch := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν Ch.chart;
    let U₀ := ASDAdjoint.OffAxisSource (G := G) ν Ch.chart;
    let c := Ch.chart.chart.symm (Completion.surfaceMap disk s);
    let pc := ASDAdjoint.coverPoint ν Ch.chart;
    let tc := ASDAdjoint.coverTangent ν Ch.chart;
    let fiberRead := fun (z : U₀) (B : Y (pc z)) =>
      let F := Ch.unitaryFrame z;
      ofOp (F.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber (pc z)) B).comp
          F.symm.toContinuousLinearEquiv.toContinuousLinearMap));
    ∀ (gc : SmoothMetric (n := 4) Z),
      (∀ (z : U₀) (u v : Z), gc.tensor z.val
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm u)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v) =
          g.tensor (pc z) (tc z u) (tc z v)) →
    ∀ (BEnd : Z → Z →L[ℝ] X →L[ℝ] X),
      (∀ v : Z, ContDiffOn ℝ ∞ (fun z => (BEnd z v : X →L[ℝ] X)) U) →
      (∀ T : ASDWeightedGauge.EndSection E, ASDWeightedGauge.SmoothEndSection E H T →
        let u : Z → X := fun z => if hz : z ∈ U₀ then fiberRead ⟨z,hz⟩ (T (pc ⟨z,hz⟩)) else 0;
        ContDiffOn ℝ ∞ u U₀ ∧ ∀ (z : U₀) (v : Z),
          fderiv ℝ u z.val v + BEnd z.val v (u z.val) = fiberRead z (DE.val T (pc z) (tc z v))) →
    let read := fun (k : ℕ) (B : Tensor k) (w : Word k) (z : Z) =>
      if hz : c + z ∈ U₀ then
        let x : U₀ := ⟨c+z,hz⟩;
        fiberRead x (B (pc x) (fun j => tc x (d (w j))))
      else 0;
    let C := fun (i : Fin 4) (z : Z) => BEnd (c+z) (d i);
    let Γ := fun (z : Z) (i j l : Fin 4) =>
      (OriginalASDDataToCoulombQuotient.originalCoverChristoffelLinear gc (c+z) (d i) (d j)).ofLp l;
    Agreement ((fun z : Z => c+z) ⁻¹' U₀) read C Γ

private abbrev PatchZ := Model 4
private abbrev PatchX := ASDWeightedGauge.EndModel
private abbrev PatchWord (k : ℕ) := Fin k → Fin 4

private theorem same_covariant_recursion_on_open
    (dir : Fin 4 → PatchZ)
    (C : Fin 4 → PatchZ → PatchX →L[ℝ] PatchX)
    (Γ : PatchZ → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (D : ∀ k : ℕ, (PatchZ → PatchX) → PatchWord k → PatchZ → PatchX)
    (hzero : ∀ f, D 0 f Fin.elim0 = f)
    (hstep : ∀ k f i (w : PatchWord k) z,
      D (k+1) f (Fin.cons i w) z =
        fderiv ℝ (D k f w) z (dir i) + C i z (D k f w z) -
          ∑ l : Fin k, ∑ j : Fin 4, Γ z i (w l) j • D k f (Function.update w l j) z)
    {T : Set PatchZ} (hT : IsOpen T) {F f : PatchZ → PatchX} (hEq : Set.EqOn F f T) :
    ∀ k w, Set.EqOn (D k F w) (D k f w) T := by
  intro k
  induction k with
  | zero =>
    intro w z hz
    have hw : w = Fin.elim0 := Subsingleton.elim _ _
    simpa only [hw, hzero] using hEq hz
  | succ k ih =>
    intro w z hz
    have hw : Fin.cons (w 0) (Fin.tail w) = w := Fin.cons_self_tail w
    rw [← hw, hstep, hstep]
    have hNear : D k F (Fin.tail w) =ᶠ[𝓝 z] D k f (Fin.tail w) :=
      Filter.Eventually.mono (hT.mem_nhds hz) (fun _ hx => ih (Fin.tail w) hx)
    rw [hNear.fderiv_eq]
    simp only [ih _ hz]

set_option linter.style.haveILetI false in
theorem the_same_normalized_patch_reads_the_actual_smooth_end_jets_on_its_test_region :
    expectedType.{u} := by
  classical
  intro K disk ν omega S G M E H V X Y
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : ∀ q : M, NormedAddCommGroup (E.Fiber q) := FramedSU2Bundle.normedFiber E
  letI : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) := FramedSU2Bundle.hermitianFiber E
  letI : ∀ q : M, NormedSpace ℝ (E.Fiber q) := FramedSU2Bundle.realNormedFiber E
  letI : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) := FramedSU2Bundle.scalarTower E
  letI : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) := ASDAdjoint.fiberFiniteDimensional E
  letI : ∀ q : M, CompleteSpace (E.Fiber q) := ASDAdjoint.fiberCompleteSpace E
  intro Z g A DE b bdim Tensor Word empty rankEq d ofOp Agreement hν
  let dClassical : Fin 4 → Z := fun i =>
    letI := Classical.propDecidable
    EuclideanSpace.single i (1 : ℝ)
  have hd : dClassical = d := by
    funext i
    apply PiLp.ext
    intro j
    by_cases h : j = i <;> simp [dClassical, d, h]
  let NativeAgreement (dir : Fin 4 → Z) (O : Set Z)
      (read : ∀ k : ℕ, Tensor k → Word k → Z → X)
      (C : Fin 4 → Z → X →L[ℝ] X) (Γ : Z → Fin 4 → Fin 4 → Fin 4 → ℝ) : Prop :=
    ∀ (a : Tensor 0) (ha : CovariantSobolev.SmoothTensor X a) (f : Z → X),
      ContDiffOn ℝ ∞ f O → (∀ z ∈ O, f z = read 0 a empty z) →
      ∀ (D : ∀ k : ℕ, (Z → X) → Word k → Z → X),
        (∀ v, D 0 v empty = v) →
        (∀ k v i (w : Word k) z,
          D (k+1) v (Fin.cons i w) z =
            fderiv ℝ (D k v w) z (dir i) + C i z (D k v w z) -
              ∑ l : Fin k, ∑ j : Fin 4, Γ z i (w l) j •
                D k v (@Function.update (Fin k) (fun _ => Fin 4)
                  (fun a b => Classical.propDecidable (a = b)) w l j) z) →
        ∀ k (w : Word k) z, z ∈ O →
          let k' := CovariantSobolev.tensorRank 0 k
          let B := EndHigherCovariantJets.smoothEndJetTensor E H g A DE a ha k
          D k f w z = read k' B (fun j => w (Fin.cast (rankEq k) j)) z
  have onPatch (O : Set Z) (read : ∀ k, Tensor k → Word k → Z → X)
      (C : Fin 4 → Z → X →L[ℝ] X) (Γ : Z → Fin 4 → Fin 4 → Fin 4 → ℝ)
      (native : NativeAgreement d O read C Γ) : Agreement O read C Γ := by
    intro a ha f hSmooth hValue F T hT hTO hEq D hzero hstep k w z hz
    have hNativeStep (r : ℕ) (v : Z → X) (i : Fin 4) (word : Word r) (x : Z) :
        D (r+1) v (Fin.cons i word) x =
          fderiv ℝ (D r v word) x (d i) + C i x (D r v word x) -
            ∑ l : Fin r, ∑ j : Fin 4, Γ x i (word l) j •
              D r v (@Function.update (Fin r) (fun _ => Fin 4)
                (fun a b => Classical.propDecidable (a = b)) word l j) x := by
      have hUpdate (l : Fin r) (j : Fin 4) :
          @Function.update (Fin r) (fun _ => Fin 4)
              (fun a b => Classical.propDecidable (a = b)) word l j =
            @Function.update (Fin r) (fun _ => Fin 4) (instDecidableEqFin r) word l j :=
        congrArg (fun inst => @Function.update (Fin r) (fun _ => Fin 4) inst word l j)
          (Subsingleton.elim _ _)
      simpa only [hUpdate] using hstep r v i word x
    exact (same_covariant_recursion_on_open d C Γ D hzero hstep hT hEq k w hz).trans
      (native a ha f hSmooth hValue D hzero hNativeStep k w z (hTO hz))
  have actual :=
    OriginalASDNormalizedFunctionsHaveTheirActualSmoothEndJets.the_actual_regular_and_axis_covariant_slots_are_the_same_smooth_native_end_jets S hν
  constructor
  · intro p c coord q O read C hC Γ
    have regular : NativeAgreement dClassical O read C Γ := actual.1 p C hC
    exact onPatch O read C Γ (Eq.mp (congrArg (fun dir => NativeAgreement dir O read C Γ) hd) regular)
  · intro s Ch U U₀ c pc tc fiberRead gc hMetric BEnd hSmooth hCorrect read C Γ
    let O : Set Z := (fun z : Z => c + z) ⁻¹' U₀
    let readFor (dir : Fin 4 → Z) (k : ℕ) (B : Tensor k) (w : Word k) (z : Z) : X :=
      if hz : c + z ∈ U₀ then
        let x : U₀ := ⟨c+z,hz⟩
        fiberRead x (B (pc x) (fun j => tc x (dir (w j))))
      else 0
    let connectionFor (dir : Fin 4 → Z) (i : Fin 4) (z : Z) := BEnd (c+z) (dir i)
    let gammaFor (dir : Fin 4 → Z) (z : Z) (i j l : Fin 4) :=
      (OriginalASDDataToCoulombQuotient.originalCoverChristoffelLinear gc
        (c+z) (dir i) (dir j)).ofLp l
    have axis : NativeAgreement dClassical O (readFor dClassical)
        (connectionFor dClassical) (gammaFor dClassical) :=
      actual.2 s gc hMetric BEnd hSmooth hCorrect
    change Agreement O (readFor d) (connectionFor d) (gammaFor d)
    exact onPatch O (readFor d) (connectionFor d) (gammaFor d)
      (Eq.mp (congrArg (fun dir =>
        NativeAgreement dir O (readFor dir) (connectionFor dir) (gammaFor dir)) hd) axis)

end KnotHolonomy.ProofExecution20261113.OriginalASDActualNormalizedPatchHasItsLocalSmoothEndJetRead
