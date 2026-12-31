import KnotHolonomy.ProofExecution20261113.OriginalASDEndOffAxisChartsGiveTheirActualTensorRecoding
import KnotHolonomy.ProofExecution20261113.OriginalASDWeakEndCorrectionsCommuteWithTheActualCover
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeWeakGaugesHaveTheirActualRegularNormalizedCores
import KnotHolonomy.ProofExecution20261113.OriginalASDMaximalWeakGaugeGivesItsActualAxisNormalizedCores
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedPatchErrorsConvergeToTheActualWeakJets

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
namespace KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedFunctionsHaveTheirActualSmoothEndJets
universe u

private def expectedType : Prop :=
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
  let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let ofOp := (ASDAdjoint.FrobeniusEnd.operatorEquiv V).symm;
  let Agreement := fun (O : Set Z)
      (read : ∀ k : ℕ, Tensor k → Word k → Z → X)
      (C : Fin 4 → Z → X →L[ℝ] X) (Γ : Z → Fin 4 → Fin 4 → Fin 4 → ℝ) =>
    ∀ (a : Tensor 0) (ha : CovariantSobolev.SmoothTensor X a)
      (f : Z → X), ContDiffOn ℝ ∞ f O →
      (∀ z ∈ O, f z = read 0 a empty z) →
    ∀ (D : ∀ k : ℕ, (Z → X) → Word k → Z → X),
      (∀ v, D 0 v empty = v) →
      (∀ k v i (w : Word k) z, D (k+1) v (Fin.cons i w) z =
        fderiv ℝ (D k v w) z (d i) + C i z (D k v w z) -
          ∑ l : Fin k, ∑ j : Fin 4, Γ z i (w l) j • D k v (Function.update w l j) z) →
    ∀ k (w : Word k) z, z ∈ O →
      let k' := CovariantSobolev.tensorRank 0 k;
      let B := EndHigherCovariantJets.smoothEndJetTensor E H g A DE a ha k;
      D k f w z = read k' B (fun j => w (Fin.cast (rankEq k) j)) z;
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


open OriginalASDDataToCoulombQuotient
open private coordinate_expansion
  from KnotHolonomy.ProofExecution20261113.OriginalASDWeakEndCorrectionsCommuteWithTheActualCover

set_option Elab.async false
set_option maxHeartbeats 1000000

private abbrev Coord := Model 4
private abbrev Direction := Fin 4
private abbrev Indices (p : ℕ) := Fin p → Direction
private abbrev direction (i : Direction) : Coord := EuclideanSpace.single i (1 : ℝ)

private theorem reading_of_rank_cast {F : ℕ → Type*} {Y : Type*}
    (read : ∀ p, F p → Indices p → Coord → Y) {p q : ℕ} (h : p = q)
    (a : F p) (w : Indices q) (z : Coord) :
    read q (cast (congrArg F h) a) w z =
      read p a (fun j => w (Fin.cast h j)) z := by
  cases h
  rfl

private theorem same_ordered_recursion {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set Coord} (hΩ : IsOpen Ω)
    (dir : Direction → Coord)
    (C : Direction → Coord → F →L[ℝ] F) (Γ : Coord → Direction → Direction → Direction → ℝ)
    (L N : ∀ k : ℕ, Indices k → Coord → F)
    (hZero : ∀ z ∈ Ω, L 0 (fun j => Fin.elim0 j) z = N 0 (fun j => Fin.elim0 j) z)
    (hL : ∀ k i (w : Indices k) z, z ∈ Ω → L (k+1) (Fin.cons i w) z =
      fderiv ℝ (L k w) z (dir i) + C i z (L k w z) -
        ∑ l : Fin k, ∑ j : Direction, Γ z i (w l) j • L k (Function.update w l j) z)
    (hN : ∀ k i (w : Indices k) z, z ∈ Ω → N (k+1) (Fin.cons i w) z =
      fderiv ℝ (N k w) z (dir i) + C i z (N k w z) -
        ∑ l : Fin k, ∑ j : Direction, Γ z i (w l) j • N k (Function.update w l j) z) :
    ∀ k (w : Indices k) z, z ∈ Ω → L k w z = N k w z := by
  intro k
  induction k with
  | zero =>
      intro w z hz
      have hw : w = fun j => Fin.elim0 j := Subsingleton.elim _ _
      rw [hw]
      exact hZero z hz
  | succ k ih =>
      intro w z hz
      let i := w 0
      let tail := Fin.tail w
      have hw : Fin.cons i tail = w := Fin.cons_self_tail w
      rw [← hw, hL k i tail z hz, hN k i tail z hz]
      have hGerm : L k tail =ᶠ[𝓝 z] N k tail := by
        filter_upwards [hΩ.mem_nhds hz] with y hy
        exact ih tail y hy
      rw [hGerm.fderiv_eq]
      simp only [ih _ z hz]

private theorem fderiv_translate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c x : Coord) {g : Coord → F} (hg : DifferentiableAt ℝ g (c + x)) :
    fderiv ℝ (fun y : Coord => g (c + y)) x = fderiv ℝ g (c + x) := by
  have hShift : HasFDerivAt (fun y : Coord => c + y) (ContinuousLinearMap.id ℝ Coord) x :=
    (hasFDerivAt_id x).const_add c
  simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using
    (hg.hasFDerivAt.comp x hShift).fderiv

private theorem coordinate_of_basis_sum {F : Type*} [AddCommGroup F] [Module ℝ F]
    {r : ℕ} (b : Module.Basis (Fin r) ℝ F) (c : Fin r → ℝ) (i : Fin r) :
    b.coord i (∑ j, c j • b j) = c i := by
  classical
  rw [map_sum, Finset.sum_eq_single i]
  · rw [map_smul]
    simp [Module.Basis.coord_apply]
  · intro j _ hji
    rw [map_smul]
    simp [Module.Basis.coord_apply, Ne.symm hji]
  · intro h
    exact (h (Finset.mem_univ i)).elim

private theorem fderiv_coordinate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {r : ℕ} (b : Module.Basis (Fin r) ℝ F) (l : Fin r)
    {f : Coord → F} {z : Coord} (hf : DifferentiableAt ℝ f z) (v : Coord) :
    b.coord l (fderiv ℝ f z v) = fderiv ℝ (fun y => b.coord l (f y)) z v := by
  let L := (b.coord l).toContinuousLinearMap
  have h := congrArg (fun A : Coord →L[ℝ] ℝ => A v)
    ((L.hasFDerivAt.comp z hf.hasFDerivAt).fderiv)
  exact h.symm

private theorem fderiv_variable_recoding {P F : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {e : Coord → Coord} {a : Coord → P} {Rec : Coord → P →L[ℝ] F}
    {y : Coord} (he : DifferentiableAt ℝ e y) (ha : DifferentiableAt ℝ a (e y))
    (hRec : DifferentiableAt ℝ Rec y) :
    let f := fun x => Rec x (a (e x));
    DifferentiableAt ℝ f y ∧ ∀ v : Coord,
      fderiv ℝ f y v =
        fderiv ℝ Rec y v (a (e y)) + Rec y (fderiv ℝ a (e y) (fderiv ℝ e y v)) := by
  intro f
  have hChain := ha.hasFDerivAt.comp y he.hasFDerivAt
  have hApply := hRec.hasFDerivAt.clm_apply hChain
  refine ⟨hApply.differentiableAt, fun v => ?_⟩
  have h := congrArg (fun L : Coord →L[ℝ] F => L v) hApply.fderiv
  change fderiv ℝ f y v =
    Rec y (fderiv ℝ a (e y) (fderiv ℝ e y v)) + fderiv ℝ Rec y v (a (e y)) at h
  exact h.trans (add_comm _ _)


set_option linter.style.haveILetI false in
set_option maxHeartbeats 2300000 in
theorem the_actual_regular_and_axis_covariant_slots_are_the_same_smooth_native_end_jets :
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
  have hDirection (i : Fin 4) : d i = direction i := by
    apply PiLp.ext
    intro j
    by_cases h : j = i <;> simp [d, direction, h]
  have hBasisDir (i : Fin 4) : EuclideanSpace.basisFun (Fin 4) ℝ i = d i := by
    apply PiLp.ext
    intro j
    by_cases h : j = i <;> simp [d, EuclideanSpace.basisFun_apply, h]
  have hCastSmooth {p q : ℕ} (h : p = q) (T : Tensor p)
      (hT : CovariantSobolev.SmoothTensor X T) :
      CovariantSobolev.SmoothTensor X (cast (congrArg Tensor h) T) := by
    cases h
    exact hT
  have hCastFirst {p q : ℕ} (h : p = q) (T : Tensor p)
      (hT : CovariantSobolev.SmoothTensor X T)
      (hS : CovariantSobolev.SmoothTensor X (cast (congrArg Tensor h) T)) :
      cast (congrArg Tensor (congrArg Nat.succ h))
          (EndHigherCovariantJets.endFirstTensor E H g DE.val T hT) =
        EndHigherCovariantJets.endFirstTensor E H g DE.val (cast (congrArg Tensor h) T) hS := by
    cases h
    rfl

  have agreement_of_step {O : Set Z} (hO : IsOpen O)
      (read : ∀ k : ℕ, Tensor k → Word k → Z → X)
      (C : Fin 4 → Z → X →L[ℝ] X) (Γ : Z → Fin 4 → Fin 4 → Fin 4 → ℝ)
      (hStep : ∀ (k : ℕ) (T : Tensor k) (hT : CovariantSobolev.SmoothTensor X T)
        (i : Fin 4) (w : Word k) (z : Z), z ∈ O →
        read (k+1) (EndHigherCovariantJets.endFirstTensor E H g DE.val T hT) (Fin.cons i w) z =
          fderiv ℝ (read k T w) z (d i) + C i z (read k T w z) -
            ∑ l : Fin k, ∑ j : Fin 4, Γ z i (w l) j • read k T (Function.update w l j) z) :
      Agreement O read C Γ := by
    intro t ht f _ hf D hD0 hDstep
    let native (k : ℕ) := EndHigherCovariantJets.smoothEndJetTensor E H g A DE t ht k
    let T (k : ℕ) : Tensor k := cast (congrArg Tensor (rankEq k)) (native k)
    have hNativeSmooth (k : ℕ) : CovariantSobolev.SmoothTensor X (native k) :=
      EndHigherCovariantJets.smoothEndJetTensor_smooth E H g A DE t ht k
    have hSmooth (k : ℕ) : CovariantSobolev.SmoothTensor X (T k) :=
      hCastSmooth (rankEq k) (native k) (hNativeSmooth k)
    have hZero : T 0 = t := by
      change native 0 = t
      exact EndHigherCovariantJets.smoothEndJetTensor_zero E H g A DE t ht
    have hSucc (k : ℕ) : T (k+1) =
        EndHigherCovariantJets.endFirstTensor E H g DE.val (T k) (hSmooth k) := by
      have hActual : native (k+1) =
          EndHigherCovariantJets.endFirstTensor E H g DE.val (native k) (hNativeSmooth k) :=
        EndHigherCovariantJets.smoothEndJetTensor_succ E H g A DE t ht k
      change cast (congrArg Tensor (rankEq (k+1))) (native (k+1)) = _
      rw [hActual]
      exact hCastFirst (rankEq k) (native k) (hNativeSmooth k) (hSmooth k)
    let F (k : ℕ) (w : Word k) := read k (T k) w
    have hBase (z : Z) (hz : z ∈ O) : D 0 f empty z = F 0 empty z := by
      change D 0 f empty z = read 0 (T 0) empty z
      rw [hD0 f, hZero]
      exact hf z hz
    have hReadStep (k : ℕ) (i : Fin 4) (w : Word k) (z : Z) (hz : z ∈ O) :
        F (k+1) (Fin.cons i w) z = fderiv ℝ (F k w) z (d i) + C i z (F k w z) -
          ∑ l : Fin k, ∑ j : Fin 4, Γ z i (w l) j • F k (Function.update w l j) z := by
      change read (k+1) (T (k+1)) (Fin.cons i w) z = _
      rw [hSucc k]
      exact hStep k (T k) (hSmooth k) i w z hz
    have hSame := same_ordered_recursion hO d C Γ (fun k => D k f) F hBase
      (fun k i w z _ => by
        have h := hDstep k f i w z
        have hDec : (fun a b : Fin k => Classical.propDecidable (a = b)) = instDecidableEqFin k :=
          Subsingleton.elim _ _
        rwa [hDec] at h) hReadStep
    intro k w z hz
    exact (hSame k w z hz).trans (reading_of_rank_cast read (rankEq k) (native k) w z)

  let nativeDomain (a : M) := CovariantWeakSobolev.chartDomain (n := 4) X (V := Y) a
  let nativeValue (a : M) (k : ℕ) (T : Tensor k) (w : Word k) (y : Z) : X :=
    let q := (extChartAt (𝓡 4) a).symm y
    (trivializationAt X Y a ⟨q, T q (fun j => chartFrame a y (w j))⟩).2
  have hNativeOpen (a : M) : IsOpen (nativeDomain a) := EndTensorChartWeakGreen.chartDomain_isOpen E H a
  have hNativeDiff (a : M) (k : ℕ) (T : Tensor k) (hT : CovariantSobolev.SmoothTensor X T)
      (w : Word k) (y : Z) (hy : y ∈ nativeDomain a) :
      DifferentiableAt ℝ (nativeValue a k T w) y :=
    ((hT a w y hy).contDiffAt ((hNativeOpen a).mem_nhds hy)).differentiableAt (by simp)
  have hCoeffWeak (a : M) (k : ℕ) (T : Tensor k) (hT : CovariantSobolev.SmoothTensor X T)
      (y : Z) (hy : y ∈ nativeDomain a) (i : Fin 4) (w : Word k) (l : Fin bdim) :
      CovariantWeakSobolev.weakPartialCoefficient X g DE.val b T
          (EndHigherCovariantJets.endFirstTensor E H g DE.val T hT) a i w l y =
        fderiv ℝ (CovariantWeakSobolev.tensorCoefficient X b T a w l) y (d i) := by
    unfold CovariantWeakSobolev.weakPartialCoefficient
    have hw : (fun j => Fin.cases i w j) = Fin.cons i w := by
      funext j
      exact Fin.cases rfl (fun _ => rfl) j
    rw [hw, EndTensorChartWeakGreen.endFirstTensor_coefficient_eq_operator E H g A DE b T hT a y hy i w l,
      EndTensorChartWeakGreen.coefficientOperator_full_value, hBasisDir]
    dsimp only [X]
    ring


  constructor
  · intro a chart coord q O read C hC Γ
    have hCont : Continuous coord := continuous_const.add continuous_id
    have hO : IsOpen O := (hNativeOpen a).preimage hCont
    have hRead (z : Z) (hz : z ∈ O) (k : ℕ) (T : Tensor k) (w : Word k) :
        read k T w z = nativeValue a k T w (coord z) := by
      have hy : coord z ∈ nativeDomain a := hz
      exact Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ)
        (trivializationAt X Y a) hy.2 (T (q z) (fun j => chartFrame a (coord z) (w j)))
    apply agreement_of_step hO read C Γ
    intro k T hT i w z hz
    let y := coord z
    have hy : y ∈ nativeDomain a := hz
    have hGerm : read k T w =ᶠ[𝓝 z] fun x => nativeValue a k T w (coord x) := by
      filter_upwards [hO.mem_nhds hz] with x hx
      exact hRead x hx k T w
    have hDeriv : fderiv ℝ (read k T w) z = fderiv ℝ (nativeValue a k T w) y := by
      rw [hGerm.fderiv_eq]
      exact fderiv_translate (chart a) z (hNativeDiff a k T hT w y hy)
    rw [hDeriv]
    simp only [hRead z hz]
    rw [hC i z]
    apply b.repr.injective
    apply Finsupp.ext
    intro l
    change b.coord l _ = b.coord l _
    have hDerivativeCoeff :
        b.coord l (fderiv ℝ (nativeValue a k T w) y (d i)) =
          fderiv ℝ (CovariantWeakSobolev.tensorCoefficient X b T a w l) y (d i) :=
      fderiv_coordinate b l (hNativeDiff a k T hT w y hy) (d i)
    rw [map_sub, map_add, coordinate_of_basis_sum, hDerivativeCoeff]
    simp only [map_sum, map_smul, smul_eq_mul]
    have hStep := EndTensorChartWeakGreen.endFirstTensor_coefficient_eq_operator
      E H g A DE b T hT a y hy i w l
    rw [EndTensorChartWeakGreen.coefficientOperator_full_value, hBasisDir] at hStep
    simpa only [Module.Basis.coord_apply, nativeValue, CovariantWeakSobolev.tensorCoefficient,
      Γ, y] using! hStep


  · intro s Ch U U₀ c pc tc fiberRead gc hMetric BEnd hBS hBRead read C Γ
    let O : Set Z := (fun z : Z => c+z) ⁻¹' U₀
    have hO : IsOpen O :=
      Ch.offAxis_open.preimage (continuous_const.add continuous_id)
    let slot (k : ℕ) (T : Tensor k) (w : Word k) (y : U₀) : X :=
      fiberRead y (T (pc y) (fun j => tc y (d (w j))))
    let uncentered (k : ℕ) (T : Tensor k) (w : Word k) (y : Z) : X :=
      if hy : y ∈ U₀ then slot k T w ⟨y,hy⟩ else 0
    apply agreement_of_step hO read C Γ
    intro k T hT i w z hz
    let y := c+z
    have hy : y ∈ U₀ := hz
    let x₀ : U₀ := ⟨y,hy⟩
    let q := pc x₀
    obtain ⟨e,hSource,hye,hTarget,heSmooth,heInv,heValue,heTangent,hRecoders⟩ :=
      OriginalASDEndOffAxisChartsGiveTheirActualTensorRecoding.each_actual_end_cover_point_has_the_same_ordinary_coordinate_and_tensor_read
        S hν.ne' s x₀
    obtain ⟨Rec,hRecSmooth,hRecValue⟩ := hRecoders k w
    have hey : e y ∈ nativeDomain q := hTarget (e.map_source hye)
    let P := EuclideanSpace ℝ ((Fin k → Fin 4) × Fin bdim)
    let arr : Z → P := EndTensorChartWeakGreen.tensorCoefficientArray E H b T q
    let Next := EndHigherCovariantJets.endFirstTensor E H g DE.val T hT
    let partials (j : Fin 4) : P := WithLp.toLp 2 (fun γ =>
      CovariantWeakSobolev.weakPartialCoefficient X g DE.val b T Next q j γ.1 γ.2 (e y))
    have hArrSmooth : ContDiffOn ℝ ∞ arr (nativeDomain q) :=
      EndTensorChartWeakGreen.tensorCoefficientArray_contDiffOn E H b T hT q
    have hArrDiff : DifferentiableAt ℝ arr (e y) :=
      ((hArrSmooth _ hey).contDiffAt ((hNativeOpen q).mem_nhds hey)).differentiableAt (by simp)
    have hPart (j : Fin 4) : fderiv ℝ arr (e y) (d j) = partials j := by
      apply PiLp.ext
      intro γ
      change (fderiv ℝ arr (e y) (d j)) γ =
        CovariantWeakSobolev.weakPartialCoefficient X g DE.val b T Next q j γ.1 γ.2 (e y)
      rw [EndTensorChartWeakGreen.tensorCoefficientArray_fderiv_component E H b T hT q _ hey γ]
      exact (hCoeffWeak q k T hT (e y) hey j γ.1 γ.2).symm
    have hArrDir (v : Z) : fderiv ℝ arr (e y) v = ∑ j : Fin 4, v.ofLp j • partials j := by
      have hExpand : (∑ j : Fin 4, v.ofLp j • d j) = v := by
        simpa only [hDirection] using coordinate_expansion v
      calc
        _ = fderiv ℝ arr (e y) (∑ j : Fin 4, v.ofLp j • d j) :=
          congrArg (fun v' : Z => fderiv ℝ arr (e y) v') hExpand.symm
        _ = _ := by simp only [map_sum, map_smul, hPart]
    have hRecGerm : uncentered k T w =ᶠ[𝓝 y] fun x => Rec x (arr (e x)) := by
      filter_upwards [e.open_source.mem_nhds hye] with x hx
      have hxu : x ∈ U₀ := hSource hx
      rw [show uncentered k T w x = slot k T w ⟨x,hxu⟩ from dite_eq_left hxu]
      simpa only [slot, hDirection, direction] using! (hRecValue T x hx).symm
    have hEDiff : DifferentiableAt ℝ (fun x : Z => e x) y :=
      ((heSmooth y hye).contDiffAt (e.open_source.mem_nhds hye)).differentiableAt (by simp)
    have hRecDiff : DifferentiableAt ℝ Rec y :=
      ((hRecSmooth y hye).contDiffAt (e.open_source.mem_nhds hye)).differentiableAt (by simp)
    obtain ⟨hDiff,hProduct⟩ := fderiv_variable_recoding (e := fun x : Z => e x) (a := arr)
      (Rec := Rec) hEDiff hArrDiff hRecDiff
    have hUncenteredDiff : DifferentiableAt ℝ (uncentered k T w) y :=
      hDiff.congr_of_eventuallyEq hRecGerm
    have hShift : fderiv ℝ (read k T w) z = fderiv ℝ (uncentered k T w) y :=
      fderiv_translate c z hUncenteredDiff
    have hDerivative : fderiv ℝ (read k T w) z (d i) =
        fderiv ℝ Rec y (d i) (arr (e y)) +
          Rec y (∑ j : Fin 4, (fderiv ℝ (fun x : Z => e x) y (d i)).ofLp j • partials j) := by
      rw [hShift, hRecGerm.fderiv_eq, hProduct (d i), hArrDir]
    have hCorrection :
        fderiv ℝ Rec y (d i) (arr (e y)) +
          Rec y (∑ j : Fin 4, (fderiv ℝ (fun x : Z => e x) y (d i)).ofLp j • partials j) =
        slot (k+1) Next (Fin.cons i w) x₀ - C i z (slot k T w x₀) +
          ∑ l : Fin k, ∑ j : Fin 4, Γ z i (w l) j • slot k T (Function.update w l j) x₀ := by
      have h :=
        OriginalASDWeakEndCorrectionsCommuteWithTheActualCover.the_same_native_weak_tensor_partial_has_the_exact_frobenius_cover_corrections
          S s gc hMetric BEnd hBS hBRead q e hSource hTarget heSmooth heInv heValue heTangent
            k w Rec hRecSmooth hRecValue T Next y hye i
      simpa only [slot, C, Γ, hDirection, direction] using! h
    have hAt (p : ℕ) (B : Tensor p) (v : Word p) :
        read p B v z = slot p B v x₀ := dite_eq_left hy
    rw [hDerivative, hCorrection]
    simp only [hAt]
    abel

end KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedFunctionsHaveTheirActualSmoothEndJets
