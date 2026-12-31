import Lean
import KnotHolonomy.ProofExecution20261113.OriginalMovingChargedProbesHaveTheirActualLocalIntegral
import KnotHolonomy.ProofExecution20261113.OriginalMovingCrossFramePathsHaveTheirActualSmoothSpatialJets
import KnotHolonomy.ProofExecution20261113.OriginalCompactBodyAffineAtomFirstJet
import KnotHolonomy.ProofExecution20261113.OriginalChargedProbesOfTheSameCompactBodyAtom
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
import KnotHolonomy.ProofExecution20261113.OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra
import KnotHolonomy.ProofExecution20261113.OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
import KnotHolonomy.ProofExecution20261113.OriginalNativeCompactInteriorHolonomyEnergy
import KnotHolonomy.ProofExecution20261113.OriginalCrossFramePathsHaveTheirSameActualPhysicalDuhamel
import KnotHolonomy.ProofExecution20261113.OriginalSmoothBodyPathsHaveTheirActualNormalizedTransport

noncomputable section
open Set Filter Function Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle Matrix Matrix.Norms.Elementwise
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open BoundaryTransport ManifoldConnections GaugeGeometry
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open B2853NativeDeterminantFrame
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 220000
set_option backward.isDefEq.respectTransparency.types false
open KnotHolonomy.Dots.Development.FlatCorrespondence
open OriginalSmoothBodyPathsHaveTheirActualNormalizedTransport
open OriginalCompactBodyAffineAtomFirstJet
open OriginalSignedNativeTransportDuhamel

open OriginalChargedProbesOfTheSameCompactBodyAtom
open OriginalCrossFramePathsHaveTheirSameActualPhysicalDuhamel
open OriginalMovingCrossFramePathsHaveTheirActualSmoothSpatialJets
attribute [local instance] LieRing.ofAssociativeRing
open MeasureTheory B2853ActualPhysicalSelfDualAtom
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open KnotHolonomy.ProofExecution20261113.OriginalMovingChargedProbesHaveTheirActualLocalIntegral
open private read_cut from KnotHolonomy.ProofExecution20261113.OriginalMovingChargedProbesHaveTheirActualLocalIntegral
open private ambientSmooth from KnotHolonomy.ProofExecution20261113.OriginalChargedProbesOfTheSameCompactBodyAtom
open private complementFrameDomain from KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction
open PhysicalTangentMetric PhysicalTangent OriginalASDSelectedSourceUsesItsActualFrames

namespace KnotHolonomy.ProofExecution20261113.OriginalMovingChargedAtomsHaveTheirTrueStrongPhysicalJet
universe u

variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}

def ActualStrongRead (S : ASDSetup.Raw.{u} disk ν omega)
    (F : ℝ → PhysicalPoint S → ActualReadVector)
    (d : PhysicalPoint S → ActualReadVector) : Prop :=
  letI : MeasurableSpace (PhysicalPoint S) := borel _
  ∃ (hf : ∀ t, MemLp (F t) 2 S.measure) (hd : MemLp d 2 S.measure),
    HasDerivAt (fun t => (hf t).toLp (F t)) (hd.toLp d) 0 ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖t‖ ≤ 1 →
      ‖(hf t).toLp (F t) - (hf 0).toLp (F 0) - t • hd.toLp d‖ ≤ C * ‖t‖ ^ (2 : ℕ)

private theorem same_endpoint {K : Representative} {disk : ImmersedDisk K} {ν : ℕ}
    {omega : ℝ} (S : ASDSetup.Raw.{u} disk ν omega)
    (A : ASDConfiguration.SmoothSU2Connection S.bundle)
    (u₀ : ASDAdjoint.CovariantTensor S.bundle 1)
    (Q : ℝ → PhysicalPoint S) (a : NativePatch S.bundle)
    (L R : NativeAffineTransport S A u₀ Q a) (r : ℝ)
    (h : Q 1 ∈ active S.bundle a) :
    (L.P r a 1 : Matrix2) = (R.P r a 1 : Matrix2) := by
  have ec : L.conn r = R.conn r := by
    apply Subtype.ext
    apply Subtype.ext
    exact (L.native r).trans (R.native r).symm
  refine R.unique r (fun i t => (L.P r i t : Matrix2)) ?_ ?_ ?_ a 1 ⟨by norm_num,h⟩
  · rw [L.start]
    rfl
  · intro i t ht
    have e := L.ode r i t ht
    rw [ec] at e
    exact ⟨(L.P r i t).property,e⟩
  · intro i j t hi hj
    rw [L.overlap r i j t hi hj]
    rfl


private theorem boundedOnCompact {E G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup G]
    (f : E → G) {U K : Set E} (hk : IsCompact K) (hs : K ⊆ U) (hf : ContinuousOn f U) :
    ∃ M : ℝ, ∀ x ∈ K, ‖f x‖ ≤ M := by
  obtain ⟨M,hM⟩ := hk.bddAbove_image (hf.norm.mono hs)
  exact ⟨M,fun x hx => hM (mem_image_of_mem _ hx)⟩

/-- Uniformity only on the chart image of the actual support. The two
mean-value inequalities vary the connection parameter, not the base point. -/
private theorem localRemainder {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {V K : Set X} (ho : IsOpen V)
    (hk : IsCompact K) (hkv : K ⊆ V) (F : X × ℝ → Y)
    (h : ContDiffOn ℝ ∞ F (V ×ˢ Set.univ)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, ∀ t : ℝ, ‖t‖ ≤ 1 →
      ‖F (x,t) - F (x,0) - t • deriv (fun s : ℝ => F (x,s)) 0‖ ≤ B * ‖t‖ ^ (2 : ℕ) := by
  let W : Set (X × ℝ) := V ×ˢ Set.univ
  let K' := K ×ˢ Metric.closedBall (0:ℝ) 1
  have hW : IsOpen W := ho.prod isOpen_univ
  have hsub : K' ⊆ W := fun _ hv => ⟨hkv hv.1, mem_univ _⟩
  have hk' : IsCompact K' := hk.prod (isCompact_closedBall _ _)
  let J := fderiv ℝ F
  have hj : ContDiffOn ℝ ∞ J W := h.fderiv_of_isOpen hW (by simp)
  have hj' : ContDiffOn ℝ ∞ (fderiv ℝ J) W := hj.fderiv_of_isOpen hW (by simp)
  obtain ⟨M,hM⟩ := boundedOnCompact (fderiv ℝ J) hk' hsub hj'.continuousOn
  let B := max M 0
  have hB : 0 ≤ B := le_max_right _ _
  refine ⟨B,hB,?_⟩
  intro x hx t ht
  let p : X × ℝ := (x,0)
  let q : X × ℝ := (x,t)
  let S := ({x} : Set X) ×ˢ Metric.closedBall (0:ℝ) ‖t‖
  have hS : Convex ℝ S := (convex_singleton x).prod (convex_closedBall _ _)
  have hp : p ∈ S := ⟨rfl,by simpa only [p,Metric.mem_closedBall,dist_self] using norm_nonneg t⟩
  have hq : q ∈ S := ⟨rfl,by simp [q]⟩
  have hi : S ⊆ K' := by
    intro y hy
    have he : y.1 = x := hy.1
    exact ⟨he.symm ▸ hx,le_trans (show dist y.2 0 ≤ ‖t‖ from hy.2) ht⟩
  have hd (y : X × ℝ) (hy : y ∈ S) :
      HasFDerivAt F (J y) y :=
    ((h y (hsub (hi hy))).contDiffAt (hW.mem_nhds (hsub (hi hy)))).differentiableAt
      (by simp) |>.hasFDerivAt
  have hJ (y : X × ℝ) (hy : y ∈ S) :
      HasFDerivAt J (fderiv ℝ J y) y :=
    ((hj y (hsub (hi hy))).contDiffAt (hW.mem_nhds (hsub (hi hy)))).differentiableAt
      (by simp) |>.hasFDerivAt
  have hJB (y) (hy : y ∈ S) : ‖fderiv ℝ J y‖ ≤ B :=
    le_trans (hM _ (hi hy)) (le_max_left _ _)
  have hDist (y : X × ℝ) (hy : y ∈ S) : ‖y-p‖ ≤ ‖t‖ := by
    have he : y.1 = x := hy.1
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · simp [p,he]
    · simpa [p,Metric.mem_closedBall] using (show y.2 ∈ Metric.closedBall (0:ℝ) ‖t‖ from hy.2)
  have hD (y : X × ℝ) (hy : y ∈ S) : ‖J y - J p‖ ≤ B * ‖t‖ :=
    (Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun w hw => (hJ w hw).hasFDerivWithinAt) hJB hS hp hy).trans
      (mul_le_mul_of_nonneg_left (hDist _ hy) hB)
  let R : X × ℝ → Y := fun y => F y - J p y
  have hR (y) (hy : y ∈ S) : HasFDerivWithinAt R (J y - J p) S y :=
    ((hd y hy).sub (J p).hasFDerivAt).hasFDerivWithinAt
  have bound := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hR hD hS hp hq
  have line : HasDerivAt (fun s : ℝ => (x,s)) ((0:X),(1:ℝ)) 0 :=
    (hasDerivAt_const (0 : ℝ) x).prodMk (hasDerivAt_id' 0)
  have htD : deriv (fun s : ℝ => F (x,s)) 0 = J p ((0:X),(1:ℝ)) :=
    ((hd p hp).comp_hasDerivAt 0 line).deriv
  have hqp : q - p = t • ((0:X),(1:ℝ)) := by apply Prod.ext <;> simp [q,p]
  have eq : F q - F p - t • J p ((0:X),(1:ℝ)) = R q - R p := by
    change _ = (F q - J p q) - (F p - J p p)
    rw [← map_smul,← hqp,map_sub]
    abel
  rw [htD,show F (x,t) - F (x,0) - t • J p ((0:X),(1:ℝ)) = R q - R p from eq]
  exact bound.trans (by rw [pow_two,← mul_assoc]; exact
    mul_le_mul_of_nonneg_left (hDist _ hq) (mul_nonneg hB (norm_nonneg _)))

private theorem smoothCut
    (S : ASDSetup.Raw.{u} disk ν omega) (ζ : PhysicalPoint S → ℝ)
    (η : ASDGeometry.TwoForm S.completion) (j : ASDAdjoint.Section S.bundle) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ ζ → smoothPhysicalTest S η →
    (∀ q ∈ tsupport ζ, ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel)) ∞
      (fun x => (⟨x,j x⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle))) q) →
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel (fun q => (localBodyAtom S ζ η j q).toContinuousMultilinearMap) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro hζ hη hj a ix
  let c := extChartAt (𝓡 4) a
  let e := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a
  let U : Set (Model 4) := c.target ∩ c.symm ⁻¹' e.baseSet
  let s (z : Model 4) := ζ (c.symm z) * η (c.symm z) (fun k => chartFrame a z (ix k))
  let T := localBodyAtom S ζ η j
  let row (z : Model 4) := (e ⟨c.symm z,T (c.symm z) (fun k => chartFrame a z (ix k))⟩).2
  change ContDiffOn ℝ ∞ row U
  intro z hz
  apply ContDiffAt.contDiffWithinAt
  let q := c.symm z
  have hΦ : ContMDiffAt 𝓘(ℝ,Model 4) (𝓡 4) ∞ (c.symm : Model 4 → PhysicalPoint S) z :=
    (contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) a z hz.1).contMDiffAt
      ((isOpen_extChartAt_target a).mem_nhds hz.1)
  have hU : IsOpen U :=
    (continuousOn_extChartAt_symm (I := 𝓡 4) a).isOpen_inter_preimage
      (isOpen_extChartAt_target a) e.open_baseSet
  have hEq (w : Model 4) (hw : w ∈ U) :
      row w = s w • (e (⟨c.symm w,j (c.symm w)⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle))).2 := by
    change (e ⟨c.symm w,T (c.symm w) (fun k => chartFrame a w (ix k))⟩).2 = _
    rw [← e.continuousLinearMapAt_apply_of_mem ℝ hw.2,
      ← e.continuousLinearMapAt_apply_of_mem ℝ hw.2]
    simp only [T,localBodyAtom,s,ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.smulRight_apply,map_smul,smul_smul]
  by_cases hq : q ∈ tsupport ζ
  · have hj' := (hj q hq).comp z hΦ
    let zT : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) := ⟨q,j q⟩
    have hE : ContMDiffAt ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel)) ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel)) ∞ e zT :=
      (e.contMDiffOn (IB := 𝓡 4) (n := ∞)).contMDiffAt
        (e.open_source.mem_nhds (e.mem_source.mpr hz.2))
    have hJRead := ((hE.comp z hj').snd).contDiffAt
    have hScalar : ContDiffAt ℝ ∞ s z :=
      ((hζ.contMDiffAt.comp z hΦ).contDiffAt).mul
        ((hη a ix z hz.1).contDiffAt ((isOpen_extChartAt_target a).mem_nhds hz.1))
    apply (hScalar.smul hJRead).congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds hz] with w hw
    exact hEq w hw
  · have h0 : ∀ᶠ w in 𝓝 z, c.symm w ∉ tsupport ζ :=
      hΦ.continuousAt.eventually (isClosed_closure.isOpen_compl.mem_nhds hq)
    apply (contDiffAt_const (c := (0 : ASDAdjoint.AdjointModel))).congr_of_eventuallyEq
    filter_upwards [h0,hU.mem_nhds hz] with w hw hwu
    have hZ : ζ (c.symm w) = 0 :=
      Function.notMem_support.mp fun hm => hw (subset_closure hm)
    simp [hEq w hwu,s,hZ]

private theorem physicalReadOnSupport
    (S : ASDSetup.Raw.{u} disk ν omega) (hG : S.GeometryConditions)
    (hFrames : ActualSourceFrameReads S) (a : NativePatch S.bundle)
    (ζ : PhysicalPoint S → ℝ) (η : ASDGeometry.TwoForm S.completion)
    (o : PhysicalPoint S) (V : Set (Model 4))
    (B : Model 4 → ASDAdjoint.AdjointModel) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (PhysicalPoint S) := borel _
    let χ := extChartAt (𝓡 4) o
    IsOpen V → ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ ζ → HasCompactSupport ζ →
    tsupport ζ ⊆ χ.source → MapsTo χ (tsupport ζ) V →
    tsupport ζ ⊆ complementFrameDomain S.bundle a.center →
    smoothPhysicalTest S η → ContDiffOn ℝ ∞ B V →
    MemLp (readOriginalFullCurvature S (localBodyAtom S ζ η
      (fun v => (normalizedActualAdjointFrame S.bundle a.center v).symm (B (χ v)))))
      2 S.measure := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (PhysicalPoint S) := borel _
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro χ hV hζ hcp hχ hm hinside hη hB
  let j := fun v => (normalizedActualAdjointFrame S.bundle a.center v).symm (B (χ v))
  refine actualCompactInteriorAtom_has_its_old_native_L2 S hG hFrames
    (localBodyAtom S ζ η j) (tsupport ζ) (smoothCut S ζ η j hζ hη ?_) hcp.isCompact ?_
  · intro v hv
    have hvc : v ∈ (chartAt (Model 4) o).source := by
      simpa only [χ,extChartAt_source] using hχ hv
    have hc : ContMDiffAt (𝓡 4) 𝓘(ℝ,Model 4) ∞ (χ : PhysicalPoint S → Model 4) v :=
      (contMDiffOn_extChartAt (I := 𝓡 4) (x := o) v hvc).contMDiffAt
        ((chartAt (Model 4) o).open_source.mem_nhds hvc)
    have ht := ((hB _ (hm hv)).contDiffAt (hV.mem_nhds (hm hv))).contMDiffAt.comp v hc
    exact normalizedActualAdjoint_inverse_smoothAt S.bundle S.adjoint a.center v
      (hinside hv) (fun p => B (χ p)) ht
  · intro v hv
    exact actualInChartAtom_zero S _ _ _ v (Function.notMem_support.mp fun h => hv (subset_closure h))

private theorem liftRemainder
    (S : ASDSetup.Raw.{u} disk ν omega) (a : NativePatch S.bundle)
    (ζ : PhysicalPoint S → ℝ) (η : ASDGeometry.TwoForm S.completion)
    (F : ℝ → PhysicalPoint S → ASDAdjoint.AdjointModel)
    (Z : PhysicalPoint S → ASDAdjoint.AdjointModel) (M : ℝ) (hM : 0 ≤ M)
    (t : ℝ) (h : ∀ v ∈ tsupport ζ, ‖F t v - F 0 v - t • Z v‖ ≤ M) :
    let U := fun v => (normalizedActualAdjointFrame S.bundle a.center v).symm
    let read := fun Y : PhysicalPoint S → ASDAdjoint.AdjointModel =>
      readOriginalFullCurvature S (localBodyAtom S ζ η (fun v => U v (Y v)))
    ∀ v, ‖read (F t) v - read (F 0) v - t • read Z v‖ ≤
      M * ‖read (fun _ => actualUnitAdjointModel) v‖ := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : ∀ q : PhysicalPoint S, NormedAddCommGroup (S.bundle.Fiber q) := FramedSU2Bundle.normedFiber S.bundle
  letI : ∀ q : PhysicalPoint S, InnerProductSpace ℂ (S.bundle.Fiber q) := FramedSU2Bundle.hermitianFiber S.bundle
  letI : ∀ q : PhysicalPoint S, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  intro U read v
  let E := fun w => if w ∈ tsupport ζ then F t w - F 0 w - t • Z w else 0
  have he (w) : ‖U w (E w)‖ ≤ M := by
    rw [LinearIsometryEquiv.norm_map]
    by_cases hw : w ∈ tsupport ζ
    · simpa only [E,if_pos hw] using h w hw
    · simpa only [E,if_neg hw,norm_zero] using hM
  have hone (w) : ‖U w actualUnitAdjointModel‖ = 1 :=
    (LinearIsometryEquiv.norm_map _ _).trans actualUnitAdjointModel_norm
  have eq : read (F t) v - read (F 0) v - t • read Z v = read E v := by
    have er (Y) : read Y v = ζ v • readAt S a η v (Y v) := read_cut S a η ζ Y v
    rw [er,er,er,er]
    by_cases hv : v ∈ tsupport ζ
    · rw [show E v = F t v - F 0 v - t • Z v by simp [E,hv], map_sub,map_sub,
        map_smul,smul_sub,smul_sub,smul_comm (ζ v) t]
    · have hz : ζ v = 0 := Function.notMem_support.mp fun h => hv (subset_closure h)
      simp [hz]
  rw [eq]
  exact actualInnerAtom_pointwise_majorized_by_same_scalar_form S ζ η (fun w => U w (E w))
    (fun w => U w actualUnitAdjointModel) M hM he hone v

private theorem commonTupleSmooth (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ (A : ASDConfiguration.SmoothSU2Connection S.bundle)
      (u₀ : ASDAdjoint.CovariantTensor S.bundle 1),
    let uPhys : ASDAdjoint.CovariantTensor S.bundle 1 := fun q => S.weight q • u₀ q
    ActualSmoothPhysicalDirection S uPhys →
    ∀ (V : Set (Model 4)) (W : Set (Model 4 × ℝ))
      (Q : Fin 2 → Model 4 × ℝ → PhysicalPoint S) (q : Model 4 → PhysicalPoint S)
      (a : NativePatch S.bundle),
      IsOpen V → IsOpen W → V ×ˢ Icc (0 : ℝ) 1 ⊆ W →
      (∀ k, ContMDiffOn 𝓘(ℝ, Model 4 × ℝ) (𝓡 4) ∞ (Q k) W) →
      (∀ k x, ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) ∞ (fun t => Q k (x,t))) →
      (∀ x ∈ V, q x ∈ active S.bundle a ∧ ∀ k, Q k (x,0) = q x ∧ Q k (x,1) = q x) →
    ∀ h : Model 4 → ℝ → Fin 2 → Matrix2,
      (∀ x ∈ V, ∀ k, ∃ L : NativeAffineTransport S A u₀ (fun t => Q k (x,t)) a,
        ∀ r, h x r k = (L.P r a 1 : Matrix2)) →
      ContDiffOn ℝ ∞ (fun z : Model 4 × ℝ => h z.1 z.2) (V ×ˢ Set.univ) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro A u₀ uPhys hu V W Q q a hV hW hVW hQ hc hEnd h hh
  have hbase (k : Fin 2) (x) (hx : x ∈ V) :
      Q k (x,0) ∈ active S.bundle a ∧ Q k (x,1) ∈ active S.bundle a := by
    obtain ⟨ha,he⟩ := hEnd x hx
    rw [(he k).1,(he k).2]
    exact ⟨ha,ha⟩
  have hH : ContDiffOn ℝ ∞ (fun z : Model 4 × ℝ => h z.1 z.2) (V ×ˢ Set.univ) := by
    apply contDiffOn_pi.mpr
    intro k
    obtain ⟨h',D',hs,_,_,hr⟩ :=
      the_original_moving_endpoint_and_its_right_translated_duhamel_jet_are_smooth
        S A u₀ hu V W (Q k) hV hW hVW (hQ k) (hc k) a a (hbase k)
    have eq : EqOn (fun z : Model 4 × ℝ => h z.1 z.2 k) h' (V ×ˢ Set.univ) := by
      intro z hz
      obtain ⟨L,hL⟩ := hh z.1 hz.1 k
      obtain ⟨R,hR,_⟩ := hr z.1 hz.1
      exact (hL z.2).trans ((same_endpoint S A u₀ _ a L R z.2 (hbase k _ hz.1).2).trans
        (hR z.2).symm)
    exact hs.congr eq
  exact hH

private theorem smoothTupleJet {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {V : Set X} (hV : IsOpen V)
    (h : X → ℝ → Y) (hH : ContDiffOn ℝ ∞ (fun z : X × ℝ => h z.1 z.2) (V ×ˢ Set.univ))
    (G : Y → Z) (hG : ContDiff ℝ ∞ G) :
    ContDiffOn ℝ ∞ (fun z : X × ℝ => G (h z.1 z.2)) (V ×ˢ Set.univ) ∧
    ∀ x ∈ V, deriv (fun t => G (h x t)) 0 = fderiv ℝ G (h x 0) (deriv (h x) 0) := by
  constructor
  · exact hG.contDiffOn.comp hH
      (show MapsTo (fun z : X × ℝ => h z.1 z.2) (V ×ˢ Set.univ) Set.univ from
        fun _ _ => mem_univ _)
  · intro x hx
    have hv : (x,(0:ℝ)) ∈ V ×ˢ Set.univ := ⟨hx,mem_univ _⟩
    have dh := ((hH _ hv).contDiffAt ((hV.prod isOpen_univ).mem_nhds hv)).differentiableAt
      (by simp)
    have hl : HasDerivAt (fun r : ℝ => (x,r)) ((0:X),(1:ℝ)) 0 :=
      (hasDerivAt_const (0:ℝ) x).prodMk (hasDerivAt_id' 0)
    have low : DifferentiableAt ℝ (h x) 0 := (dh.hasFDerivAt.comp_hasDerivAt 0 hl).differentiableAt
    exact ((hG.differentiable (by simp)
      (h x 0)).hasFDerivAt.comp_hasDerivAt 0 low.hasDerivAt).deriv

private theorem strongAtom
    (S : ASDSetup.Raw.{u} disk ν omega) (hG : S.GeometryConditions)
    (hFrames : ActualSourceFrameReads S) (a : NativePatch S.bundle)
    (ζ : PhysicalPoint S → ℝ) (η : ASDGeometry.TwoForm S.completion)
    (o : PhysicalPoint S) (V : Set (Model 4))
    (F : Model 4 → ℝ → ASDAdjoint.AdjointModel) (Z : Model 4 → ASDAdjoint.AdjointModel) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (PhysicalPoint S) := borel _
    let χ := extChartAt (𝓡 4) o
    IsOpen V → ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ ζ → HasCompactSupport ζ →
    tsupport ζ ⊆ χ.source → MapsTo χ (tsupport ζ) V →
    tsupport ζ ⊆ complementFrameDomain S.bundle a.center →
    smoothPhysicalTest S η →
    ContDiffOn ℝ ∞ (fun z : Model 4 × ℝ => F z.1 z.2) (V ×ˢ Set.univ) →
    (∀ x ∈ V, deriv (F x) 0 = Z x) →
        let Ω := fun t => localBodyAtom S ζ η
          (fun v => (normalizedActualAdjointFrame S.bundle a.center v).symm (F (χ v) t))
        let T := localBodyAtom S ζ η
          (fun v => (normalizedActualAdjointFrame S.bundle a.center v).symm (Z (χ v)))
        ActualStrongRead S (fun t => readOriginalFullCurvature S (Ω t))
          (readOriginalFullCurvature S T) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (PhysicalPoint S) := borel _
  intro χ hV hζ hcp hχ hm hi hη hF hd Ω T
  have hs (t : ℝ) : ContDiffOn ℝ ∞ (fun x => F x t) V :=
    hF.comp (show ContDiff ℝ ∞ (fun x : Model 4 => (x,t)) from
      contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hx => ⟨hx,mem_univ _⟩)
  have hf (t : ℝ) : MemLp (readOriginalFullCurvature S (Ω t)) 2 S.measure :=
    physicalReadOnSupport S hG hFrames a ζ η o V (fun x => F x t)
      hV hζ hcp hχ hm hi hη (hs t)
  let g := readOriginalFullCurvature S (localBodyAtom S ζ η
    (fun v => (normalizedActualAdjointFrame S.bundle a.center v).symm actualUnitAdjointModel))
  have hg : MemLp g 2 S.measure :=
    physicalReadOnSupport S hG hFrames a ζ η o V (fun _ => actualUnitAdjointModel)
      hV hζ hcp hχ hm hi hη contDiffOn_const
  have hK : IsCompact (χ '' tsupport ζ) :=
    hcp.isCompact.image_of_continuousOn ((continuousOn_extChartAt (I := 𝓡 4) o).mono hχ)
  have hkv : χ '' tsupport ζ ⊆ V := hm.image_subset
  obtain ⟨B,hB,hr⟩ := localRemainder hV hK hkv (fun z => F z.1 z.2) hF
  have he (t : ℝ) (ht : ‖t‖ ≤ 1) (v) :
      ‖readOriginalFullCurvature S (Ω t) v - readOriginalFullCurvature S (Ω 0) v -
        t • readOriginalFullCurvature S T v‖ ≤ (B * ‖t‖ ^ 2) * ‖g v‖ := by
    refine liftRemainder S a ζ η (fun r w => F (χ w) r) (fun w => Z (χ w))
      (B * ‖t‖ ^ 2) (mul_nonneg hB (sq_nonneg _)) t ?_ v
    intro w hw
    rw [← hd _ (hm hw)]
    exact hr _ (mem_image_of_mem _ hw) t ht
  obtain ⟨hdT,hbound,hjet⟩ :=
    B2863ActualAffineCompactEndpoint.strong_physical_jet_of_fixed_quadratic_majorant
      S.measure (fun t => readOriginalFullCurvature S (Ω t)) (readOriginalFullCurvature S T)
      g hf hg B hB he
  refine ⟨hf,hdT,hjet,B * ‖hg.toLp g‖,mul_nonneg hB (norm_nonneg _),?_⟩
  intro t ht
  exact (hbound t ht).trans_eq (mul_right_comm _ _ _)

def ExpectedMovingStrongColumnB3075 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (PhysicalPoint S) := borel _
    S.GeometryConditions → ActualSourceFrameReads S →
    ∀ (A : ASDConfiguration.SmoothSU2Connection S.bundle)
      (u₀ : ASDAdjoint.CovariantTensor S.bundle 1),
    let uPhys : ASDAdjoint.CovariantTensor S.bundle 1 := fun q => S.weight q • u₀ q
    ActualSmoothPhysicalDirection S uPhys →
    ∀ (V : Set (Model 4)) (W : Set (Model 4 × ℝ))
      (Q : Fin 2 → Model 4 × ℝ → PhysicalPoint S) (q : Model 4 → PhysicalPoint S)
      (a : NativePatch S.bundle),
      IsOpen V → IsOpen W → V ×ˢ Icc (0 : ℝ) 1 ⊆ W →
      (∀ k, ContMDiffOn 𝓘(ℝ, Model 4 × ℝ) (𝓡 4) ∞ (Q k) W) →
      (∀ k x, ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) ∞ (fun t => Q k (x,t))) →
      (∀ x ∈ V, q x ∈ active S.bundle a ∧ ∀ k, Q k (x,0) = q x ∧ Q k (x,1) = q x) →
    ∀ h : Model 4 → ℝ → Fin 2 → Matrix2,
      (∀ x ∈ V, ∀ k, ∃ L : NativeAffineTransport S A u₀ (fun t => Q k (x,t)) a,
        ∀ r, h x r k = (L.P r a 1 : Matrix2)) →
      ContDiffOn ℝ ∞ (fun z : Model 4 × ℝ => h z.1 z.2) (V ×ˢ Set.univ) ∧
      ∀ (o : PhysicalPoint S) (ζ : PhysicalPoint S → ℝ)
        (η : ASDGeometry.TwoForm S.completion) (δ : ℝ) (b : Bool),
        let χ := extChartAt (𝓡 4) o
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ ζ → HasCompactSupport ζ →
        tsupport ζ ⊆ χ.source → MapsTo χ (tsupport ζ) V →
        (∀ v ∈ tsupport ζ, q (χ v) = v) →
        (∀ v, ASDGeometry.hodgeAt S.completion S.metricData.metric v (η v) = η v) →
        smoothPhysicalTest S η → 0 < δ →
        let F := fun (x : Model 4) (t : ℝ) => chargedAmbient (0 : Fin 2) 1 δ b (h x t)
        let Z := fun x => fderiv ℝ (chargedAmbient (0 : Fin 2) 1 δ b) (h x 0) (deriv (h x) 0)
        let Ω := fun t => localBodyAtom S ζ η
          (fun v => (normalizedActualAdjointFrame S.bundle a.center v).symm (F (χ v) t))
        let T := localBodyAtom S ζ η
          (fun v => (normalizedActualAdjointFrame S.bundle a.center v).symm (Z (χ v)))
        (∀ t, ASDClosedGraph.selfDualPart S.bundle S.metricData.metric (Ω t) = Ω t) ∧
        (∀ t v, v ∉ tsupport ζ → Ω t v = 0) ∧
        ActualStrongRead S (fun t => readOriginalFullCurvature S (Ω t))
          (readOriginalFullCurvature S T)

theorem the_original_moving_charged_column_has_its_strong_physical_derivative :
    ExpectedMovingStrongColumnB3075.{u} := by
  intro K disk ν omega S
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (PhysicalPoint S) := borel _
  intro hG hFrames A u₀ uPhys hu V W Q q a hV hW hVW hQ hc hEnd h hh
  have hH := commonTupleSmooth S A u₀ hu V W Q q a hV hW hVW hQ hc hEnd h hh
  refine ⟨hH,?_⟩
  intro o ζ η δ b χ hζ hcp hχ hm hq hsd hη hδ F Z Ω T
  have hi : tsupport ζ ⊆ complementFrameDomain S.bundle a.center := by
    intro w hw
    have hh' := (hEnd _ (hm hw)).1.1.1
    rwa [hq w hw] at hh'
  have hf := smoothTupleJet hV h hH (chargedAmbient (0 : Fin 2) 1 δ b)
    (ambientSmooth (0 : Fin 2) 1 δ hδ b)
  let j := fun t v => (normalizedActualAdjointFrame S.bundle a.center v).symm (F (χ v) t)
  refine ⟨fun t => actualInChartAtom_selfDual S ζ η (j t) hsd,?_,?_⟩
  · intro t v hv
    exact actualInChartAtom_zero S ζ η (j t) v (Function.notMem_support.mp fun h => hv (subset_closure h))
  · exact strongAtom S hG hFrames a ζ η o V F Z hV hζ hcp hχ hm hi hη hf.1 hf.2

def ExpectedSamePhysicalAndNormalizedJetsB3075 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (PhysicalPoint S) := borel _
    S.GeometryConditions → ActualSourceFrameReads S →
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight → (∀ v, 0 < S.weight v) →
    ∀ (A : ASDConfiguration.SmoothSU2Connection S.bundle)
      (u₀ : ASDAdjoint.CovariantTensor S.bundle 1),
    let uPhys : ASDAdjoint.CovariantTensor S.bundle 1 := fun q => S.weight q • u₀ q
    ActualSmoothPhysicalDirection S uPhys →
    ∀ (V : Set (Model 4)) (W : Set (Model 4 × ℝ))
      (Q : Fin 2 → Model 4 × ℝ → PhysicalPoint S) (q : Model 4 → PhysicalPoint S)
      (a : NativePatch S.bundle),
      IsOpen V → IsOpen W → V ×ˢ Icc (0 : ℝ) 1 ⊆ W →
      (∀ k, ContMDiffOn 𝓘(ℝ, Model 4 × ℝ) (𝓡 4) ∞ (Q k) W) →
      (∀ k x, ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) ∞ (fun t => Q k (x,t))) →
      (∀ x ∈ V, q x ∈ active S.bundle a ∧ ∀ k, Q k (x,0) = q x ∧ Q k (x,1) = q x) →
    ∃ (h : Model 4 → ℝ → Fin 2 → Matrix2) (D : Model 4 → Fin 2 → Matrix2),
      (∀ p ∈ V, HasDerivAt (h p) (D p) 0 ∧
        ∀ k, ∃ L : NativeAffineTransport S A u₀ (fun t => Q k (p,t)) a,
          (∀ r, h p r k = (L.P r a 1 : Matrix2)) ∧
          D p k = -(h p 0 k * (∫ s in (0:ℝ)..1, matrixTimeExtend L.U s))) ∧
      ∀ (o : PhysicalPoint S) (U : Set (PhysicalPoint S)),
        let χ := extChartAt (𝓡 4) o
        IsOpen U → U ⊆ χ.source → MapsTo χ U V → (∀ v ∈ U, q (χ v) = v) →
        ∀ (p : PhysicalPoint S), p ∈ U →
        ∀ (η : ASDGeometry.TwoForm S.completion) (ψ₀ : PhysicalPoint S → ActualReadVector),
          (∀ v, ASDGeometry.hodgeAt S.completion S.metricData.metric v (η v) = η v) →
          smoothPhysicalTest S η →
          let L := normalizedL S a η ψ₀
          ContinuousOn L U →
          (∃ (w : ℂ) (Y : ASDAdjoint.AdjointModel), ASDAdjoint.modelMatrix Y = X w ∧ L p Y ≠ 0) →
          ∀ (u₁ u₂ x y : ℂ) (c d δ : ℝ),
            u₁ * star u₁ = 1 → u₂ * star u₂ = 1 → 0 < δ → 2*δ ≤ 4*u₁.im^2 →
            h (χ p) 0 0 = normalDiag u₁ → h (χ p) 0 1 = normalDiag u₂ →
            D (χ p) 0 * star (h (χ p) 0 0) = c • H + X x →
            D (χ p) 1 * star (h (χ p) 0 1) = d • H + X y →
            (¬ ∃ w : ℂ, x = (1-u₁^2)*w ∧ y = (1-u₂^2)*w) →
            ∃ (b : Bool) (σ : ℝ) (ζ : PhysicalPoint S → ℝ),
              let Z := fun x => fderiv ℝ (chargedAmbient (0 : Fin 2) 1 δ b) (h x 0) (D x)
              let T := localBodyAtom S ζ η
                (fun v => (normalizedActualAdjointFrame S.bundle a.center v).symm (Z (χ v)))
              let Ω := fun t => localBodyAtom S ζ η
                (fun v => (normalizedActualAdjointFrame S.bundle a.center v).symm
                  (chargedAmbient (0 : Fin 2) 1 δ b (h (χ v) t)))
              let F := fun t => readOriginalFullCurvature S (Ω t)
              let dF := readOriginalFullCurvature S T
              let f := fun v => inner ℝ (ψ₀ v) ((S.weight v)⁻¹ • readOriginalFullCurvature S T v)
              (σ = 1 ∨ σ = -1) ∧ ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ ζ ∧
              HasCompactSupport ζ ∧ tsupport ζ ⊆ U ∧ (∀ v, 0 ≤ ζ v) ∧
              (∀ᶠ v in 𝓝 p, ζ v = 1) ∧
              ASDClosedGraph.selfDualPart S.bundle S.metricData.metric T = T ∧
              (∀ v ∈ U, HasDerivAt
                (fun r => chargedAmbient (0 : Fin 2) 1 δ b (h (χ v) r)) (Z (χ v)) 0) ∧
              (∀ v, f v = ζ v * L v (Z (χ v))) ∧
              (∀ v ∈ tsupport ζ, 0 < σ * L v (Z (χ v))) ∧
              Continuous f ∧ Integrable f S.measure ∧ 0 < σ * (∫ v, f v ∂S.measure) ∧
              (∀ t, ASDClosedGraph.selfDualPart S.bundle S.metricData.metric (Ω t) = Ω t) ∧
              (∀ t v, v ∉ tsupport ζ → Ω t v = 0) ∧
              ActualStrongRead S F dF ∧
              ActualStrongRead S (fun t v => (S.weight v)⁻¹ • F t v)
                (fun v => (S.weight v)⁻¹ • dF v)

theorem the_same_charged_bump_has_both_true_strong_physical_jets_and_strict_sign :
    ExpectedSamePhysicalAndNormalizedJetsB3075.{u} := by
  intro K disk ν omega S
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (PhysicalPoint S) := borel _
  intro hG hFrames hWeight hpos A u₀ uPhys hu V W Q q a hV hW hVW hQ hc hEnd
  obtain ⟨h,D,hD,hselect⟩ := the_actual_normalized_body_pair_has_a_strict_local_integral
    S hG A u₀ hu V W Q q a hV hW hVW hQ hc hEnd
  have hh (x) (hx : x ∈ V) (k : Fin 2) : ∃ L : NativeAffineTransport S A u₀
      (fun t => Q k (x,t)) a, ∀ r, h x r k = (L.P r a 1 : Matrix2) := by
    obtain ⟨L,hL,_⟩ := (hD _ hx).2 k
    exact ⟨L,hL⟩
  have hall := (the_original_moving_charged_column_has_its_strong_physical_derivative
    S hG hFrames A u₀ hu V W Q q a hV hW hVW hQ hc hEnd h hh).2
  refine ⟨h,D,hD,?_⟩
  intro o U χ hU hχ hm hq p hp η ψ₀ hsd hη L hL hw
  intro u₁ u₂ x y c d δ hu₁ hu₂ hδ hs he hf hpx hpy hn
  obtain ⟨b,σ,ζ,hσ,hζ,hcp,hUζ,hζ0,hζ1,hsT,hDZ,hpair,hstrict,hcont,hint,hsgn⟩ :=
    hselect o U hU hχ hm hq p hp η ψ₀ hsd hη hL hw u₁ u₂ x y c d δ hu₁ hu₂ hδ hs he hf hpx hpy hn
  refine ⟨b,σ,ζ,?_⟩
  intro Z T Ω F dF f
  have ordinary := hall o ζ η δ b hζ hcp (hUζ.trans hχ) (fun _ hv => hm (hUζ hv))
    (fun _ hv => hq _ (hUζ hv)) hsd hη hδ
  refine ⟨hσ,hζ,hcp,hUζ,hζ0,hζ1,hsT,hDZ,hpair,hstrict,hcont,hint,hsgn,
    ordinary.1,ordinary.2.1,?_⟩
  let B := fun t v => chargedAmbient (0:Fin 2) 1 δ b (h (χ v) t)
  let Z' := fun v => fderiv ℝ (chargedAmbient (0:Fin 2) 1 δ b)
    (h (χ v) 0) (deriv (h (χ v)) 0)
  let atom := fun (τ : PhysicalPoint S → ℝ) (Y : PhysicalPoint S → ASDAdjoint.AdjointModel) =>
    readOriginalFullCurvature S (localBodyAtom S τ η
      (fun v => (normalizedActualAdjointFrame S.bundle a.center v).symm (Y v)))
  have ez : atom ζ Z' = dF := by
    funext v
    change atom ζ Z' v = atom ζ (fun w => Z (χ w)) v
    dsimp only [atom]
    rw [read_cut,read_cut]
    by_cases hv : v ∈ tsupport ζ
    · have hz : Z' v = Z (χ v) := by
        dsimp only [Z',Z]
        rw [(hD _ (hm (hUζ hv))).1.deriv]
      rw [hz]
    · have hz : ζ v = 0 := Function.notMem_support.mp fun h => hv (subset_closure h)
      simp [hz]
  constructor
  · rw [← ez]
    exact ordinary.2.2
  · let τ := fun v => (S.weight v)⁻¹ * ζ v
    have hτ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ τ := by
      have hi : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun v => (S.weight v)⁻¹) := by
        intro v
        have hix : ContDiffAt ℝ ∞ (fun x : ℝ => x⁻¹) (S.weight v) :=
          contDiffAt_id.inv (hpos v).ne'
        exact hix.contMDiffAt.comp v (hWeight v)
      exact hi.mul hζ
    have hsub : tsupport τ ⊆ tsupport ζ := by
      apply closure_mono
      intro v hv
      exact fun hz => hv (show τ v = 0 from by simp [τ,show ζ v = 0 from hz])
    have hct : HasCompactSupport τ := hcp.isCompact.of_isClosed_subset
      (isClosed_tsupport _) hsub
    have hnorm := (hall o τ η δ b hτ hct (hsub.trans (hUζ.trans hχ))
      (fun _ hv => hm (hUζ (hsub hv))) (fun _ hv => hq _ (hUζ (hsub hv))) hsd hη hδ).2.2
    have e (Y : PhysicalPoint S → ASDAdjoint.AdjointModel) (v) :
        atom τ Y v = (S.weight v)⁻¹ • atom ζ Y v := by
      dsimp only [atom]
      rw [read_cut,read_cut]
      exact mul_smul _ _ _
    have e1 : (fun t v => (S.weight v)⁻¹ • F t v) = fun t => atom τ (B t) :=
      funext fun t => funext fun v => (e (B t) v).symm
    have e2 : (fun v => (S.weight v)⁻¹ • dF v) = atom τ Z' := by
      rw [← ez]
      exact funext fun v => (e Z' v).symm
    rw [e1,e2]
    exact hnorm

#print axioms the_original_moving_charged_column_has_its_strong_physical_derivative
#print axioms the_same_charged_bump_has_both_true_strong_physical_jets_and_strict_sign
end KnotHolonomy.ProofExecution20261113.OriginalMovingChargedAtomsHaveTheirTrueStrongPhysicalJet
