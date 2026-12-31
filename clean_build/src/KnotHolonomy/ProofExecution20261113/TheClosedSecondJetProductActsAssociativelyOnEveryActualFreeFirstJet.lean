import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport

noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence KnotHolonomy.FullContracts20261013
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators Topology
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family
open KnotHolonomy.Dots.Development.SmoothTorusDescent
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 16500000
set_option maxRecDepth 14000
open KnotHolonomy.Dots.Development.BoundaryTransport (planeToTorus)
open KnotHolonomy.Analysis.SU2BoundaryAngular (transportPhase boundaryTransportMatrix)
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover

open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open KnotHolonomy.FullContracts20261013.BoundaryFloerGauge
open KnotHolonomy.ProofExecution20261113.B2853CompactTupleTransport
open scoped Classical
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open scoped unitInterval
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped ENNReal NNReal ComplexConjugate
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement (act)
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.Geometry

namespace KnotHolonomy.ProofExecution20261113.TheClosedSecondJetProductActsAssociativelyOnEveryActualFreeFirstJet

universe u

local notation "JetSpace" => EuclideanSpace ℝ (Fin 3)
local notation "jetAxis" => (fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ))
local notation "ballGrad" => (fun (f : JetSpace → ℝ) (p : JetSpace) =>
  (WithLp.toLp 2 (fun i : Fin 3 => fderiv ℝ f p (jetAxis i)) : JetSpace))
local notation "ballJet" => (fun (b : JetSpace → JetSpace) (p : JetSpace) =>
  (WithLp.toLp 2 (Fin.cases (motive := fun _ : Fin 4 => JetSpace)
    (b p) (fun i => fderiv ℝ b p (jetAxis i))) : PiLp 2 (fun _ : Fin 4 => JetSpace)))

private theorem gradient_smooth {f : JetSpace → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (ballGrad f) := by
  have hD : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hCoordinates : ContDiff ℝ 1 (fun p i => fderiv ℝ f p (jetAxis i)) :=
    contDiff_pi.2 fun i => hD.clm_apply contDiff_const
  have hToLp : ContDiff ℝ 1 (@WithLp.toLp 2 (Fin 3 → ℝ)) := PiLp.contDiff_toLp
  exact hToLp.comp hCoordinates

private theorem gradient_mul {f g : JetSpace → ℝ} (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) :
    ballGrad (fun p => f p * g p) =
      fun p => f p • ballGrad g p + g p • ballGrad f p := by
  funext p
  have hDf := (hf.differentiable (by norm_num) p).hasFDerivAt
  have hDg := (hg.differentiable (by norm_num) p).hasFDerivAt
  apply PiLp.ext
  intro i
  simp only [PiLp.add_apply, PiLp.smul_apply]
  change fderiv ℝ (f * g) p (jetAxis i) =
    f p • fderiv ℝ g p (jetAxis i) + g p • fderiv ℝ f p (jetAxis i)
  rw [(hDf.mul hDg).fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]

private theorem jet_gradient_one (p : JetSpace) :
    ballJet (ballGrad (fun _ : JetSpace => (1 : ℝ))) p = 0 := by
  have hGrad : ballGrad (fun _ : JetSpace => (1 : ℝ)) = fun _ => 0 := by
    funext x
    apply PiLp.ext
    intro i
    simp
  rw [hGrad]
  apply PiLp.ext
  intro i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => simp

private theorem on_closure {A : Type} [TopologicalSpace A] {U : Set A} {P : A → Prop}
    (hClosed : IsClosed {x | P x}) (h : ∀ x ∈ U, P x) {x : A}
    (hx : x ∈ closure U) : P x := by
  have hSubset : U ⊆ {x | P x} := by
    intro y hy
    exact h y hy
  exact closure_minimal hSubset hClosed hx

private theorem on_two_closures {A C : Type} [TopologicalSpace A] [TopologicalSpace C]
    {U : Set A} {V : Set C} {P : A → C → Prop}
    (hClosedLeft : ∀ y, IsClosed {x | P x y})
    (hClosedRight : ∀ x, IsClosed {y | P x y})
    (h : ∀ x ∈ U, ∀ y ∈ V, P x y)
    {x : A} {y : C} (hx : x ∈ closure U) (hy : y ∈ closure V) : P x y :=
  on_closure (hClosedLeft y)
    (fun x hx => on_closure (hClosedRight x) (h x hx) hy) hx

theorem the_closed_second_jet_product_and_its_actual_action_are_unital_and_associative :
  let E := EuclideanSpace ℝ (Fin 3)
    let e := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
    let V := PiLp 2 (fun _ : Fin 4 => E)
    let jet := fun (b : E → E) (p : E) =>
      (WithLp.toLp 2 (Fin.cases (motive := fun _ : Fin 4 => E)
        (b p) (fun i => fderiv ℝ b p (e i))) : V)
    let B := Metric.ball (0 : E) 1
    let μ := (volume : Measure E).restrict B
    let H := Lp V 2 μ
    let d := fun (i : Fin 3) (f : E → ℝ) (p : E) => fderiv ℝ f p (e i)
    let grad := fun (f : E → ℝ) (p : E) =>
      (WithLp.toLp 2 (fun i : Fin 3 => d i f p) : E)
    let K := Metric.closedBall (0 : E) 1
    let Z := {z : H | ∃ b : E → E, ContDiff ℝ 1 b ∧ (⇑z =ᵐ[μ] jet b)}
    let X := C(↥K, ℝ)
    let S := {q : X × H | ∃ f : E → ℝ, ContDiff ℝ 2 f ∧
      (∀ x : ↥K, q.1 x = f x.val) ∧ (⇑q.2 =ᵐ[μ] jet (grad f))}
    ∀ M : X × H →L[ℝ] H →L[ℝ] H,
      (∀ w : H, M (1,0) w = w) →
      (∀ q ∈ S, ∀ w ∈ Z, ∀ (f : E → ℝ) (b : E → E),
        ContDiff ℝ 2 f → ContDiff ℝ 1 b → (∀ p : ↥K, q.1 p = f p.val) →
        (⇑q.2 =ᵐ[μ] jet (grad f)) → (⇑w =ᵐ[μ] jet b) →
          (⇑(M q w) =ᵐ[μ] jet (fun p => f p • b p))) →
      (∀ b c : E → E, ContDiff ℝ 1 b → ContDiff ℝ 1 c →
        ∀ z w : H, (⇑z =ᵐ[μ] jet b) → (⇑w =ᵐ[μ] jet c) →
          (⇑(z + w) =ᵐ[μ] jet (fun p => b p + c p))) →
      let mul := fun (q r : X × H) => (q.1 * r.1, M q r.2 + M r q.2)
      let one : X × H := (1,0)
      one ∈ S ∧ (∀ q, mul one q = q) ∧ (∀ q r, mul q r = mul r q) ∧
      (∀ q ∈ S, q.2 ∈ Z ∧ (∀ w ∈ Z, M q w ∈ Z) ∧ ∀ r ∈ S, mul q r ∈ S) ∧
      (∀ q ∈ closure S, q.2 ∈ closure Z ∧ (∀ w ∈ closure Z, M q w ∈ closure Z) ∧
        ∀ r ∈ closure S, mul q r ∈ closure S ∧
          (∀ w ∈ closure Z, M (mul q r) w = M q (M r w)) ∧
          (∀ s ∈ closure S, mul (mul q r) s = mul q (mul r s))) := by
  intro E e V jet B μ H d grad K Z X S M hUnit hAction hAdd mul one
  have hOne : one ∈ S := by
    refine ⟨fun _ => 1, contDiff_const, fun _ => rfl, ?_⟩
    exact (Lp.coeFn_zero V 2 μ).trans
      (Eventually.of_forall fun p => (jet_gradient_one p).symm)
  have hLeftUnit (q : X × H) : mul one q = q := by
    apply Prod.ext
    · change 1 * q.1 = q.1
      exact one_mul _
    · change M (1, 0) q.2 + M q 0 = q.2
      rw [hUnit, map_zero, add_zero]
  have hComm (q r : X × H) : mul q r = mul r q :=
    Prod.ext (mul_comm _ _) (add_comm _ _)

  have hSlot (q : X × H) (hq : q ∈ S) : q.2 ∈ Z := by
    obtain ⟨f, hf, _, hfJet⟩ := hq
    exact ⟨grad f, gradient_smooth hf, hfJet⟩
  have hSmoothAction (q : X × H) (hq : q ∈ S) (w : H) (hw : w ∈ Z) :
      M q w ∈ Z := by
    obtain ⟨f, hf, hfVal, hfJet⟩ := (show q ∈ S from hq)
    obtain ⟨b, hb, hbJet⟩ := (show w ∈ Z from hw)
    exact ⟨fun p => f p • b p, (hf.of_le (by norm_num)).smul hb,
      hAction q hq w hw f b hf hb hfVal hfJet hbJet⟩

  have hReadMul (q r : X × H) (hq : q ∈ S) (hr : r ∈ S)
      (f g : E → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
      (hfVal : ∀ x : ↥K, q.1 x = f x.val) (hgVal : ∀ x : ↥K, r.1 x = g x.val)
      (hfJet : ⇑q.2 =ᵐ[μ] jet (grad f)) (hgJet : ⇑r.2 =ᵐ[μ] jet (grad g)) :
      (∀ x : ↥K, (mul q r).1 x = f x.val * g x.val) ∧
        (⇑(mul q r).2 =ᵐ[μ] jet (grad (fun p => f p * g p))) := by
    have hfGrad : ContDiff ℝ 1 (grad f) := gradient_smooth hf
    have hgGrad : ContDiff ℝ 1 (grad g) := gradient_smooth hg
    have hfg : ⇑(M q r.2) =ᵐ[μ] jet (fun p => f p • grad g p) :=
      hAction q hq r.2 (hSlot r hr) f (grad g) hf hgGrad hfVal hfJet hgJet
    have hgf : ⇑(M r q.2) =ᵐ[μ] jet (fun p => g p • grad f p) :=
      hAction r hr q.2 (hSlot q hq) g (grad f) hg hfGrad hgVal hgJet hfJet
    constructor
    · intro x
      change q.1 x * r.1 x = _
      rw [hfVal, hgVal]
    · have hSum := hAdd _ _ ((hf.of_le (by norm_num)).smul hgGrad)
          ((hg.of_le (by norm_num)).smul hfGrad) _ _ hfg hgf
      have hGrad : grad (fun p => f p * g p) =
          fun p => f p • grad g p + g p • grad f p := gradient_mul hf hg
      change ⇑(M q r.2 + M r q.2) =ᵐ[μ] jet (grad (fun p => f p * g p))
      rw [hGrad]
      exact hSum
  have hSmoothMul (q : X × H) (hq : q ∈ S) (r : X × H) (hr : r ∈ S) :
      mul q r ∈ S := by
    obtain ⟨f, hf, hfVal, hfJet⟩ := (show q ∈ S from hq)
    obtain ⟨g, hg, hgVal, hgJet⟩ := (show r ∈ S from hr)
    obtain ⟨hVal, hJet⟩ := hReadMul q r hq hr f g hf hg hfVal hgVal hfJet hgJet
    exact ⟨fun p => f p * g p, hf.mul hg, hVal, hJet⟩

  -- The two actions have the same smooth witness on the ball.
  have hSmoothAssoc (q : X × H) (hq : q ∈ S) (r : X × H) (hr : r ∈ S)
      (w : H) (hw : w ∈ Z) : M (mul q r) w = M q (M r w) := by
    obtain ⟨f, hf, hfVal, hfJet⟩ := (show q ∈ S from hq)
    obtain ⟨g, hg, hgVal, hgJet⟩ := (show r ∈ S from hr)
    obtain ⟨b, hb, hbJet⟩ := (show w ∈ Z from hw)
    obtain ⟨hfgVal, hfgJet⟩ := hReadMul q r hq hr f g hf hg hfVal hgVal hfJet hgJet
    have hgb : ContDiff ℝ 1 (fun p => g p • b p) := (hg.of_le (by norm_num)).smul hb
    have hgbJet := hAction r hr w hw g b hg hb hgVal hgJet hbJet
    have hLeft := hAction (mul q r) (hSmoothMul q hq r hr) w hw
      (fun p => f p * g p) b (hf.mul hg) hb hfgVal hfgJet hbJet
    have hRight := hAction q hq (M r w) (hSmoothAction r hr w hw)
      f (fun p => g p • b p) hf hgb hfVal hfJet hgbJet
    have hFunctions : (fun p => (f p * g p) • b p) =
        fun p => f p • (g p • b p) := by
      funext p
      exact mul_smul _ _ _
    rw [hFunctions] at hLeft
    exact Lp.ext (hLeft.trans hRight.symm)

  have hContinuousAction {Y : Type} [TopologicalSpace Y] {q : Y → X × H} {w : Y → H}
      (hq : Continuous q) (hw : Continuous w) : Continuous (fun y => M (q y) (w y)) :=
    (M.continuous.comp hq).clm_apply hw
  have hContinuousMul {Y : Type} [TopologicalSpace Y] {q r : Y → X × H}
      (hq : Continuous q) (hr : Continuous r) : Continuous (fun y => mul (q y) (r y)) :=
    ((continuous_fst.comp hq).mul (continuous_fst.comp hr)).prodMk
      ((hContinuousAction hq (continuous_snd.comp hr)).add
        (hContinuousAction hr (continuous_snd.comp hq)))
  have hClosedSlot (q : X × H) (hq : q ∈ closure S) : q.2 ∈ closure Z := by
    exact on_closure (P := fun q : X × H => q.2 ∈ closure Z)
      (isClosed_closure.preimage continuous_snd)
      (fun q hq => subset_closure (hSlot q hq)) hq
  have hClosedAction (q : X × H) (hq : q ∈ closure S) (w : H) (hw : w ∈ closure Z) :
      M q w ∈ closure Z :=
    on_two_closures (P := fun q w => M q w ∈ closure Z)
      (fun _ => isClosed_closure.preimage (hContinuousAction continuous_id continuous_const))
      (fun _ => isClosed_closure.preimage (hContinuousAction continuous_const continuous_id))
      (fun q hq w hw => subset_closure (hSmoothAction q hq w hw)) hq hw
  have hClosedMul (q : X × H) (hq : q ∈ closure S)
      (r : X × H) (hr : r ∈ closure S) : mul q r ∈ closure S :=
    on_two_closures (P := fun q r => mul q r ∈ closure S)
      (fun _ => isClosed_closure.preimage (hContinuousMul continuous_id continuous_const))
      (fun _ => isClosed_closure.preimage (hContinuousMul continuous_const continuous_id))
      (fun q hq r hr => subset_closure (hSmoothMul q hq r hr)) hq hr

  have hClosedAssoc (q : X × H) (hq : q ∈ closure S) (r : X × H) (hr : r ∈ closure S)
      (w : H) (hw : w ∈ closure Z) : M (mul q r) w = M q (M r w) := by
    refine on_two_closures (P := fun q r => M (mul q r) w = M q (M r w))
      (fun r => ?_) (fun q => ?_) (fun q hq r hr => ?_) hq hr
    · exact isClosed_eq
        (hContinuousAction (hContinuousMul continuous_id continuous_const) continuous_const)
        (hContinuousAction continuous_id continuous_const)
    · exact isClosed_eq
        (hContinuousAction (hContinuousMul continuous_const continuous_id) continuous_const)
        (hContinuousAction continuous_const (hContinuousAction continuous_id continuous_const))
    · exact on_closure (P := fun w => M (mul q r) w = M q (M r w))
        (isClosed_eq (hContinuousAction continuous_const continuous_id)
          (hContinuousAction continuous_const (hContinuousAction continuous_const continuous_id)))
        (hSmoothAssoc q hq r hr) hw

  refine ⟨hOne, hLeftUnit, hComm, ?_, ?_⟩
  · exact fun q hq => ⟨hSlot q hq, hSmoothAction q hq, hSmoothMul q hq⟩
  · intro q hq
    refine ⟨hClosedSlot q hq, hClosedAction q hq, fun r hr => ?_⟩
    refine ⟨hClosedMul q hq r hr, hClosedAssoc q hq r hr, fun s hs => ?_⟩
    apply Prod.ext
    · change (q.1 * r.1) * s.1 = q.1 * (r.1 * s.1)
      exact mul_assoc _ _ _
    · have hsqr : M s (M q r.2) = M q (M s r.2) := by
        rw [← hClosedAssoc s hs q hq _ (hClosedSlot r hr),
          ← hClosedAssoc q hq s hs _ (hClosedSlot r hr), hComm s q]
      have hsrq : M s (M r q.2) = M (mul r s) q.2 := by
        rw [← hClosedAssoc s hs r hr _ (hClosedSlot q hq), hComm s r]
      change M (mul q r) s.2 + M s (M q r.2 + M r q.2) =
        M q (M r s.2 + M s r.2) + M (mul r s) q.2
      rw [map_add, map_add, hClosedAssoc q hq r hr _ (hClosedSlot s hs), hsqr, hsrq]
      exact (add_assoc _ _ _).symm

end KnotHolonomy.ProofExecution20261113.TheClosedSecondJetProductActsAssociativelyOnEveryActualFreeFirstJet
