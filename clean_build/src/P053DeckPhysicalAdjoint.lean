import P053DeckPairing
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import BoundaryDensityGram
import BoundaryDensityMeasureTools
import P026AtlasDerivatives
import Mathlib.MeasureTheory.Function.Jacobian
import GeometryOrthonormalGram
import GeometrySourcePairing
import GeometryNativeProductTransport
import GeometryCutoffDeckGerm


/-! Restricted-domain version of the same physical finite-deck average.
Only almost-everywhere measurability on the original measure is required.
The map identity and the physical covariance retain their exact inputs. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxErrors 20
set_option maxHeartbeats 400000
open MeasureTheory Set Function
open scoped BigOperators ENNReal
namespace P053.DeckPairing
universe u v w
variable {X : Type u} [MeasurableSpace X]
  {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type w} [Fintype G] [Nonempty G]

/- Integration of the original finite pullback sum against an invariant
physical section. The only change of variables is actual measure preservation. -/
theorem integral_pullbackAverage_of_map
    (μ : Measure X) (P : X → F →L[ℝ] F →L[ℝ] ℝ)
    (act : G → X → X) (forward back : G → X → F →L[ℝ] F)
    (u f : X → F)
    (hmeasurable : ∀ g, AEMeasurable (act g) μ)
    (hmap : ∀ g, Measure.map (act g) μ = μ)
    (hu : ∀ g, ∀ᵐ x ∂μ, u (act g x) = forward g x (u x))
    (hinverse : ∀ g, ∀ᵐ x ∂μ, ∀ v, forward g x (back g x v) = v)
    (hphysical : ∀ g, ∀ᵐ x ∂μ, ∀ v w,
      P (act g x) (forward g x v) (forward g x w) = P x v w)
    (hintegrable : Integrable (fun x => P x (u x) (f x)) μ) :
    (∫ x, P x (u x) (pullbackAverage act back f x) ∂μ) =
      ∫ x, P x (u x) (f x) ∂μ := by
  have hpoint (g : G) :
      (fun x => P x (u x) (back g x (f (act g x)))) =ᵐ[μ]
        (fun x => P (act g x) (u (act g x)) (f (act g x))) := by
    filter_upwards [hu g, hinverse g, hphysical g] with x hx hi hp
    exact pairing_pullback P act forward back u f g x hx hi hp
  have hmapint (g : G) : Integrable (fun x => P x (u x) (f x))
      (Measure.map (act g) μ) := by
    rw [hmap g]
    exact hintegrable
  have hint (g : G) : Integrable
      (fun x => P x (u x) (back g x (f (act g x)))) μ :=
    ((hmapint g).comp_aemeasurable (hmeasurable g)).congr (hpoint g).symm
  have he (g : G) :
      (∫ x, P x (u x) (back g x (f (act g x))) ∂μ) =
        ∫ x, P x (u x) (f x) ∂μ := by
    rw [integral_congr_ae (hpoint g)]
    have hm : AEStronglyMeasurable (fun x => P x (u x) (f x))
        (Measure.map (act g) μ) := by
      rw [hmap g]
      exact hintegrable.aestronglyMeasurable
    have hi := integral_map (hmeasurable g) hm
    rw [hmap g] at hi
    exact hi.symm
  have hlin : (fun x => P x (u x) (pullbackAverage act back f x)) =
      (fun x => (Fintype.card G : ℝ)⁻¹ *
        ∑ g : G, P x (u x) (back g x (f (act g x)))) := by
    funext x
    simp only [pullbackAverage, map_smul, map_sum, smul_eq_mul]
  rw [hlin, integral_const_mul, integral_finset_sum _ (fun g _ => hint g)]
  simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]

end P053.DeckPairing



/-! The literal normalized native metric density is preserved by every
actual native deck map. The Jacobian is derived from NativeMetricData's
metric covariance; no Euclidean-isometry or determinant-one premise is used. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxErrors 20
set_option maxHeartbeats 600000
open Set Function MeasureTheory
open scoped ContDiff Topology BigOperators ENNReal
open KnotHolonomy.ContractRevision20261117.SourceForward0306

namespace P053.DeckPhysicalMeasure
universe u
variable {M : Type u} [TopologicalSpace M]
  (A : NativeAtlasData M) (g : NativeMetricData A) (i : A.Chart)
local notation "eBasis" => (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis
local instance nativeBorel : BorelSpace A.Model := PiLp.borelSpace 2

/- One chart-order divisor, and the actual native metric Gram density. -/
def density (z : A.Model) : ℝ :=
  ((A.order i : ℕ) : ℝ)⁻¹ * Real.sqrt (Matrix.det (fun a c => g.tensor i z (eBasis a) (eBasis c)))

theorem density_nonneg (z : A.Model) : 0 ≤ density A g i z :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)

theorem density_continuous : ContinuousOn (density A g i) (A.domain i) := by
  have hgram : ContinuousOn
      (fun z : A.Model => (fun a c : Fin A.dimension => g.tensor i z (eBasis a) (eBasis c)))
      (A.domain i) := by
    apply continuousOn_pi.mpr
    intro a
    apply continuousOn_pi.mpr
    intro c
    exact ((g.smooth i).continuousOn.clm_apply continuousOn_const).clm_apply continuousOn_const
  exact continuousOn_const.mul
    (Real.continuous_sqrt.comp_continuousOn (continuous_id.matrix_det.comp_continuousOn hgram))

/- Exact Riemannian Jacobian covariance at the original native point. -/
theorem density_deck_jacobian (k : ZMod (A.order i)) (z : A.Model)
    (hz : z ∈ A.domain i) :
    density A g i z = |(fderiv ℝ (A.deck i k) z).det| *
      density A g i (A.deck i k z) := by
  have hgram : (fun a c : Fin A.dimension => g.tensor i z (eBasis a) (eBasis c)) =
      (fun a c : Fin A.dimension => g.tensor i (A.deck i k z)
        (A.deckDerivative i k z (eBasis a)) (A.deckDerivative i k z (eBasis c))) := by
    funext a c
    exact (g.deck_covariant i k z hz (eBasis a) (eBasis c)).symm
  unfold density
  erw [hgram, P038.BoundaryDensity.continuous_gram_pullback_density eBasis
    (g.tensor i (A.deck i k z)) (A.deckDerivative i k z).toContinuousLinearMap,
    GG29Construction.deckDerivative_eq_fderiv A i k z hz]
  ring

theorem deck_image (k : ZMod (A.order i)) : A.deck i k '' A.domain i = A.domain i := by
  apply Set.Subset.antisymm
  · rintro _ ⟨z,hz,rfl⟩
    exact A.deck_mem i k z hz
  · intro z hz
    refine ⟨A.deck i (-k) z, A.deck_mem i (-k) z hz, ?_⟩
    rw [← A.deck_add i k (-k) z hz, add_neg_cancel, A.deck_zero i z hz]

theorem deck_injective (k : ZMod (A.order i)) : Set.InjOn (A.deck i k) (A.domain i) := by
  intro z hz w hw he
  have h := congrArg (A.deck i (-k)) he
  rw [← A.deck_add i (-k) k z hz, ← A.deck_add i (-k) k w hw,
    neg_add_cancel, A.deck_zero i z hz, A.deck_zero i w hw] at h
  exact h

/- The original full native chart measure, supported on its true domain. -/
def chartMeasure : Measure A.Model :=
  (volume.restrict (A.domain i)).withDensity (fun z => ENNReal.ofReal (density A g i z))

theorem chartMeasure_domain : ∀ᵐ z ∂chartMeasure A g i, z ∈ A.domain i :=
  (Measure.ae_le_iff_absolutelyContinuous.mpr (withDensity_absolutelyContinuous _ _))
    (ae_restrict_mem (A.domain_open i).measurableSet)

theorem deck_aemeasurable (k : ZMod (A.order i)) :
    AEMeasurable (A.deck i k) (chartMeasure A g i) :=
  ((A.deck_smooth i k).continuousOn.aemeasurable (A.domain_open i).measurableSet).mono_ac
    (withDensity_absolutelyContinuous _ _)

/- Every actual deck map preserves the same physical measure. Behavior
outside the chart domain is irrelevant and no global measurable extension is assumed. -/
theorem deck_map_chartMeasure (k : ZMod (A.order i)) :
    Measure.map (A.deck i k) (chartMeasure A g i) = chartMeasure A g i := by
  have hd : ∀ z ∈ A.domain i,
      HasFDerivWithinAt (A.deck i k) (fderiv ℝ (A.deck i k) z) (A.domain i) z := by
    intro z hz
    exact ((((A.deck_smooth i k) z hz).contDiffAt
      ((A.domain_open i).mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hρ : AEMeasurable (density A g i) (volume.restrict (A.domain i)) :=
    (density_continuous A g i).aemeasurable (A.domain_open i).measurableSet
  have himage : AEMeasurable (density A g i)
      (volume.restrict (A.deck i k '' A.domain i)) := by
    rw [deck_image A i k]
    exact hρ
  have hm := _root_.P038.BoundaryDensity.density_map_of_jacobian
    (A.domain i) (A.domain_open i).measurableSet (A.deck i k)
    (fun z => fderiv ℝ (A.deck i k) z) hd (deck_injective A i k)
    (density A g i) (density A g i) hρ himage (density_deck_jacobian A g i k)
  rw [deck_image A i k, restrict_withDensity (A.domain_open i).measurableSet] at hm
  exact hm

end P053.DeckPhysicalMeasure


/-! Covariance of the actual inverse-Gram tensor pairing under the true
native deck derivative. All covariant slots and the actual metric-Lie
coefficient transport are retained. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxErrors 20
set_option maxHeartbeats 600000
open Set Function
open scoped ContDiff Topology BigOperators Matrix
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets P038Geometry

namespace P053.DeckPhysicalPairing
universe u v
variable {M : Type u} [TopologicalSpace M]
  (A : NativeAtlasData M) (F : A.Chart → Type v)
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
  (B : NativeAdjointData A F) (g : NativeMetricData A)
  (i : A.Chart) (z : A.Model)
local notation "eBasis" => (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis

/- The fixed physical tensor pairing evaluated in any actual metric
orthonormal basis; no auxiliary Euclidean norm replaces it. -/
theorem orthonormal_pairing {q : ℕ}
    (c : Module.Basis (Fin A.dimension) ℝ A.Model)
    (hc : ∀ a b, g.tensor i z (c a) (c b) = if a = b then 1 else 0)
    (T U : NativeOrdered A.dimension q (F i)) :
    (∑ a : Fin q → Fin A.dimension, inner ℝ (T (fun j => c (a j)))
      (U (fun j => c (a j)))) = nativeOrderedPairing (V := F) g i z T U := by
  rw [ordered_frame_inner_contraction]
  simp only [P038Geometry.orthonormalBasis_inverseGram_entry (g.tensor i z) c hc,
    nativeOrderedPairing]

/- Metric covariance of a tensor whose actual transported tangent slots
satisfy the native coefficient deck law. -/
theorem pairing_of_true_slots (q : ℕ) (k : ZMod (A.order i))
    (hz : z ∈ A.domain i) (T U T' U' : NativeOrdered A.dimension q (F i))
    (hT : ∀ v : Fin q → A.Model,
      T' (fun j => A.deckDerivative i k z (v j)) = B.deck i k (T v))
    (hU : ∀ v : Fin q → A.Model,
      U' (fun j => A.deckDerivative i k z (v j)) = B.deck i k (U v)) :
    nativeOrderedPairing (V := F) g i (A.deck i k z) T' U' =
      nativeOrderedPairing (V := F) g i z T U := by
  let c0 : Module.Basis (Fin A.dimension) ℝ A.Model :=
    metricUnitBasis (g.tensor i z) (g.symmetric i z hz) (g.positive i z hz) eBasis
  let c : Module.Basis (Fin A.dimension) ℝ A.Model :=
    c0.map (A.deckDerivative i k z).toLinearEquiv
  have hc0 (a : Fin A.dimension) : c0 a = actualTangentFrame g i z a := by
    dsimp [c0]
    rw [metricUnitBasis_apply, actualTangentFrame_on g i z hz]
  have hc (a : Fin A.dimension) : c a = A.deckDerivative i k z (actualTangentFrame g i z a) := by
    change (A.deckDerivative i k z).toLinearEquiv (c0 a) = _
    rw [hc0]
    rfl
  have hcorth (a b' : Fin A.dimension) :
      g.tensor i (A.deck i k z) (c a) (c b') = if a = b' then 1 else 0 := by
    rw [hc a,hc b',g.deck_covariant i k z hz]
    rw [actualTangentFrame_on g i z hz,actualTangentFrame_on g i z hz]
    exact metricUnitFrame_orthonormal (g.tensor i z) (g.symmetric i z hz)
      (g.positive i z hz) eBasis a b'
  rw [← orthonormal_pairing A F g i (A.deck i k z) c hcorth]
  erw [← actualTangentFrame_pairing (V := F i) g i z hz T U]
  apply Finset.sum_congr rfl
  intro a _
  simp only [hc]
  rw [hT,hU]
  exact B.deck_inner i k _ _

/- The original constructed ordered transport supplies every true slot. -/
theorem ordered_deck_pairing (q : ℕ) (k : ZMod (A.order i))
    (hz : z ∈ A.domain i) (T U : NativeOrdered A.dimension q (F i)) :
    nativeOrderedPairing (V := F) g i (A.deck i k z)
      ((GG29Construction.orderedData A F B q).deck i k z T)
      ((GG29Construction.orderedData A F B q).deck i k z U) =
      nativeOrderedPairing (V := F) g i z T U := by
  apply pairing_of_true_slots A F B g i z q k hz T U
  · intro v
    have h := GG29Construction.ordered_deck_true_slots A F B q i k z hz T v
    rw [← GG29Construction.deckDerivative_eq_fderiv A i k z hz] at h
    exact h
  · intro v
    have h := GG29Construction.ordered_deck_true_slots A F B q i k z hz U v
    rw [← GG29Construction.deckDerivative_eq_fderiv A i k z hz] at h
    exact h

/- The same intrinsic contraction for the original alternating transport. -/
theorem alternating_deck_pairing (q : ℕ) (k : ZMod (A.order i))
    (hz : z ∈ A.domain i) (T U : NativeAlternating A.dimension q (F i)) :
    nativeOrderedPairing (V := F) g i (A.deck i k z)
      (((GG29Construction.alternatingData A F B q).deck i k z T).toContinuousMultilinearMap)
      (((GG29Construction.alternatingData A F B q).deck i k z U).toContinuousMultilinearMap) =
      nativeOrderedPairing (V := F) g i z T.toContinuousMultilinearMap U.toContinuousMultilinearMap := by
  apply pairing_of_true_slots A F B g i z q k hz
    T.toContinuousMultilinearMap U.toContinuousMultilinearMap
  · intro v
    have h := GG29Construction.alternating_deck_true_slots A F B q i k z hz T v
    rw [← GG29Construction.deckDerivative_eq_fderiv A i k z hz] at h
    exact h
  · intro v
    have h := GG29Construction.alternating_deck_true_slots A F B q i k z hz U v
    rw [← GG29Construction.deckDerivative_eq_fderiv A i k z hz] at h
    exact h

/- Continuous bilinear version of the same actual native tensor pairing. -/
def orderedPairingCLM (q : ℕ) :
    NativeOrdered A.dimension q (F i) →L[ℝ]
      NativeOrdered A.dimension q (F i) →L[ℝ] ℝ :=
  ∑ a : Fin q → Fin A.dimension,
    (innerSL ℝ).bilinearComp
      (orderedEvaluation (fun j => actualTangentFrame g i z (a j)))
      (orderedEvaluation (fun j => actualTangentFrame g i z (a j)))

theorem orderedPairingCLM_eq (q : ℕ) (hz : z ∈ A.domain i)
    (T U : NativeOrdered A.dimension q (F i)) :
    orderedPairingCLM A F g i z q T U = nativeOrderedPairing (V := F) g i z T U := by
  simp only [orderedPairingCLM, ContinuousLinearMap.sum_apply]
  change (∑ a : Fin q → Fin A.dimension, inner ℝ
    (T (fun j => actualTangentFrame g i z (a j)))
    (U (fun j => actualTangentFrame g i z (a j)))) = _
  simpa only [nativeOrderedPairing] using
    (actualTangentFrame_pairing (V := F i) g i z hz T U)

/- Actual pairing covariance in precisely the curried CLM type consumed
by the finite native averaging theorem. -/
theorem orderedPairingCLM_deck (q : ℕ) (k : ZMod (A.order i))
    (hz : z ∈ A.domain i) (T U : NativeOrdered A.dimension q (F i)) :
    orderedPairingCLM A F g i (A.deck i k z) q
      ((GG29Construction.orderedData A F B q).deck i k z T)
      ((GG29Construction.orderedData A F B q).deck i k z U) =
      orderedPairingCLM A F g i z q T U := by
  rw [orderedPairingCLM_eq A F g i (A.deck i k z) q (A.deck_mem i k z hz),
    orderedPairingCLM_eq A F g i z q hz]
  exact ordered_deck_pairing A F B g i z q k hz T U



/- The genuine scalar/exterior pairing retains the original 1/2 factor
on ordered two-form slots. The alternating fibre is not enlarged. -/
def genuineTargetPairingCLM :
    (NativeOrdered A.dimension 0 (F i) × NativeAlternating A.dimension 2 (F i)) →L[ℝ]
      (NativeOrdered A.dimension 0 (F i) × NativeAlternating A.dimension 2 (F i)) →L[ℝ] ℝ :=
  (orderedPairingCLM A F g i z 0).bilinearComp
    (ContinuousLinearMap.fst ℝ _ _) (ContinuousLinearMap.fst ℝ _ _) +
  (1/2 : ℝ) • (orderedPairingCLM A F g i z 2).bilinearComp
    ((ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ).comp
      (ContinuousLinearMap.snd ℝ _ _))
    ((ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ).comp
      (ContinuousLinearMap.snd ℝ _ _))

theorem genuineTargetPairingCLM_eq (hz : z ∈ A.domain i)
    (T U : NativeOrdered A.dimension 0 (F i) × NativeAlternating A.dimension 2 (F i)) :
    genuineTargetPairingCLM A F g i z T U =
      nativeOrderedPairing (V := F) g i z T.1 U.1 +
      (1/2 : ℝ) * nativeOrderedPairing (V := F) g i z
        T.2.toContinuousMultilinearMap U.2.toContinuousMultilinearMap := by
  change orderedPairingCLM A F g i z 0 T.1 U.1 +
    (1/2 : ℝ) * orderedPairingCLM A F g i z 2
      T.2.toContinuousMultilinearMap U.2.toContinuousMultilinearMap = _
  rw [orderedPairingCLM_eq A F g i z 0 hz, orderedPairingCLM_eq A F g i z 2 hz]

/- Covariance for the literal product of the original scalar and
alternating transports used by genuine target reconstruction. -/
theorem genuineTargetPairingCLM_deck [T2Space M]
    (k : ZMod (A.order i)) (hz : z ∈ A.domain i)
    (T U : NativeOrdered A.dimension 0 (F i) × NativeAlternating A.dimension 2 (F i)) :
    genuineTargetPairingCLM A F g i (A.deck i k z)
      ((_root_.P038.NativeProductTransport.transport A
        (fun j => NativeOrdered A.dimension 0 (F j))
        (fun j => NativeAlternating A.dimension 2 (F j))
        (GG29Construction.orderedData A F B 0).toNativeLinearTransport
        (GG29Construction.alternatingData A F B 2).toNativeLinearTransport).deck i k z T)
      ((_root_.P038.NativeProductTransport.transport A
        (fun j => NativeOrdered A.dimension 0 (F j))
        (fun j => NativeAlternating A.dimension 2 (F j))
        (GG29Construction.orderedData A F B 0).toNativeLinearTransport
        (GG29Construction.alternatingData A F B 2).toNativeLinearTransport).deck i k z U) =
      genuineTargetPairingCLM A F g i z T U := by
  rw [genuineTargetPairingCLM_eq A F g i (A.deck i k z) (A.deck_mem i k z hz),
    genuineTargetPairingCLM_eq A F g i z hz]
  change nativeOrderedPairing (V := F) g i (A.deck i k z)
      ((GG29Construction.orderedData A F B 0).deck i k z T.1)
      ((GG29Construction.orderedData A F B 0).deck i k z U.1) +
    (1/2 : ℝ) * nativeOrderedPairing (V := F) g i (A.deck i k z)
      (((GG29Construction.alternatingData A F B 2).deck i k z T.2).toContinuousMultilinearMap)
      (((GG29Construction.alternatingData A F B 2).deck i k z U.2).toContinuousMultilinearMap) = _
  rw [ordered_deck_pairing A F B g i z 0 k hz, alternating_deck_pairing A F B g i z 2 k hz]

section Source
variable [T2Space M]

/- Covariance of the literal actual source-frame physical pairing. -/
theorem sourceFrame_deck_pairing (k : ZMod (A.order i))
    (hz : z ∈ A.domain i) (T U : NativeOrdered A.dimension 1 (F i)) :
    inner ℝ
      (actualSourceFrame g B i (A.deck i k z)
        ((GG29Construction.orderedData A F B 1).deck i k z T))
      (actualSourceFrame g B i (A.deck i k z)
        ((GG29Construction.orderedData A F B 1).deck i k z U)) =
      inner ℝ (actualSourceFrame g B i z T) (actualSourceFrame g B i z U) := by
  rw [actualSourceFrame_intrinsic_pairing g B i (A.deck i k z) (A.deck_mem i k z hz),
    actualSourceFrame_intrinsic_pairing g B i z hz]
  exact ordered_deck_pairing A F B g i z 1 k hz T U

end Source

end P053.DeckPhysicalPairing


/-! Adjointness of the literal original finite-deck packet average in its
physical pairing. The measure and pairing conditions are explicit native
geometry conditions, not an assumed Sobolev or weak-graph estimate. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxErrors 20
set_option maxHeartbeats 800000
open MeasureTheory Set Function
open scoped BigOperators
open KnotHolonomy.ContractRevision20261117.SourceForward0306

namespace P053.DeckPairingNative
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  (A : NativeAtlasData M) (AL : NativeAtlasLaws A)
  (F : A.Chart → Type v)
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  (R : NativeLinearTransport A F)
  (RL : GG29Construction.TransportLaws A AL F R)
  (i : A.Chart)
local instance nativeOrderNeZero : NeZero (A.order i) := ⟨(A.order_pos i).ne'⟩

/- This inverse law is derived from the original stored native transport
laws at the actual deck-transformed point. -/
include AL RL in
theorem deck_forward_backward (g : ZMod (A.order i)) (x : A.Model)
    (hx : x ∈ A.domain i) (v : F i) :
    R.deck i g x (R.deck i (-g) (A.deck i g x) v) = v := by
  have h := RL.deck_add i g (-g) (A.deck i g x) (A.deck_mem i g x hx) v
  rw [add_neg_cancel, RL.deck_zero i (A.deck i g x) (A.deck_mem i g x hx)] at h
  rw [← A.deck_add i (-g) g x hx, neg_add_cancel, A.deck_zero i x hx] at h
  exact h.symm

/- No alternate averaging map is used: the finite sum is the original
averageRaw, with the same ZMod order normalization and backward transport. -/
theorem average_eq_pullbackAverage (f : A.Model → F i) (x : A.Model)
    (hx : x ∈ A.domain i) :
    P038NativePacket.average A F R i f x =
      P053.DeckPairing.pullbackAverage (A.deck i)
        (fun g y => R.deck i (-g) (A.deck i g y)) f x := by
  simp only [P038NativePacket.average,if_pos hx,P038NativePacket.averageRaw,
    P053.DeckPairing.pullbackAverage,ZMod.card]

variable (μ : Measure A.Model)
  (P : A.Model → F i →L[ℝ] F i →L[ℝ] ℝ)
  (hμ : ∀ᵐ x ∂μ, x ∈ A.domain i)
  (hmeasure : ∀ g : ZMod (A.order i), MeasurePreserving (A.deck i g) μ μ)
  (hphysical : ∀ (g : ZMod (A.order i)) (x : A.Model), x ∈ A.domain i →
    ∀ v w : F i,
      P (A.deck i g x) (R.deck i g x v) (R.deck i g x w) = P x v w)

/- The actual native average is adjoint to the inclusion of invariant
sections in the same physical L² pairing and the same original chart measure. -/
include AL RL hμ hmeasure hphysical in
theorem integral_average (u f : A.Model → F i)
    (hu : ∀ (g : ZMod (A.order i)) (x : A.Model), x ∈ A.domain i →
      u (A.deck i g x) = R.deck i g x (u x))
    (hintegrable : Integrable (fun x => P x (u x) (f x)) μ) :
    (∫ x, P x (u x) (P038NativePacket.average A F R i f x) ∂μ) =
      ∫ x, P x (u x) (f x) ∂μ := by
  have hraw := P053.DeckPairing.integral_pullbackAverage μ P (A.deck i)
    (fun g x => R.deck i g x)
    (fun g x => R.deck i (-g) (A.deck i g x)) u f hmeasure
    (fun g => hμ.mono (fun x hx => hu g x hx))
    (fun g => hμ.mono (fun x hx v => deck_forward_backward A AL F R RL i g x hx v))
    (fun g => hμ.mono (fun x hx => hphysical g x hx)) hintegrable
  refine (integral_congr_ae ?_).trans hraw
  filter_upwards [hμ] with x hx
  rw [average_eq_pullbackAverage A F R i f x hx]

variable {K : Set A.Model} (η : P038.Cutoffs.NativeCutoff A i K)
  {r : ℕ} (G : A.Model → NativeE r →L[ℝ] F i)

/- The exact cutoff/deck/inverse-frame packet used by original
reconstructCoreStage is adjoint to the same cutoff localization. -/
include AL RL hμ hmeasure hphysical in
theorem integral_actual_field (u : A.Model → F i) (f : A.Model → NativeE r)
    (hu : ∀ (g : ZMod (A.order i)) (x : A.Model), x ∈ A.domain i →
      u (A.deck i g x) = R.deck i g x (u x))
    (hintegrable : Integrable (fun x => P x (η.value x • u x) (G x (f x))) μ) :
    (∫ x, P x (u x) (P038CutoffDeckPacket.field A F R η G f x) ∂μ) =
      ∫ x, P x (η.value x • u x) (G x (f x)) ∂μ := by
  have hηu (g : ZMod (A.order i)) (x : A.Model) (hx : x ∈ A.domain i) :
      η.value (A.deck i g x) • u (A.deck i g x) =
        R.deck i g x (η.value x • u x) := by
    rw [η.invariant g x hx,hu g x hx,map_smul]
  have h := integral_average A AL F R RL i μ P hμ hmeasure hphysical
    (fun x => η.value x • u x) (fun x => G x (f x)) hηu hintegrable
  refine (integral_congr_ae ?_).trans h
  exact Filter.Eventually.of_forall (fun x => by
    dsimp only
    rw [P038CutoffDeckPacket.field_factor A F R η G f x]
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul])


include AL RL in
/- The same literal native average under its exact restricted chart measure. -/
theorem integral_average_of_map
    (hdom : ∀ᵐ x ∂μ, x ∈ A.domain i)
    (hmeasurable : ∀ k : ZMod (A.order i), AEMeasurable (A.deck i k) μ)
    (hmap : ∀ k : ZMod (A.order i), Measure.map (A.deck i k) μ = μ)
    (hpair : ∀ (k : ZMod (A.order i)) (x : A.Model), x ∈ A.domain i →
      ∀ v w : F i, P (A.deck i k x) (R.deck i k x v) (R.deck i k x w) = P x v w)
    (u f : A.Model → F i)
    (hu : ∀ (k : ZMod (A.order i)) (x : A.Model), x ∈ A.domain i →
      u (A.deck i k x) = R.deck i k x (u x))
    (hintegrable : Integrable (fun x => P x (u x) (f x)) μ) :
    (∫ x, P x (u x) (P038NativePacket.average A F R i f x) ∂μ) =
      ∫ x, P x (u x) (f x) ∂μ := by
  have hraw := P053.DeckPairing.integral_pullbackAverage_of_map μ P (A.deck i)
    (fun k x => R.deck i k x)
    (fun k x => R.deck i (-k) (A.deck i k x)) u f hmeasurable hmap
    (fun k => hdom.mono (fun x hx => hu k x hx))
    (fun k => hdom.mono (fun x hx v => deck_forward_backward A AL F R RL i k x hx v))
    (fun k => hdom.mono (fun x hx => hpair k x hx)) hintegrable
  refine (integral_congr_ae ?_).trans hraw
  filter_upwards [hdom] with x hx
  rw [average_eq_pullbackAverage A F R i f x hx]

include AL RL in
/- Exact cutoff and physical inverse-frame packet, on the same actual
chart measure. The cutoff is the original invariant cutoff itself. -/
theorem integral_actual_field_of_map
    (hdom : ∀ᵐ x ∂μ, x ∈ A.domain i)
    (hmeasurable : ∀ k : ZMod (A.order i), AEMeasurable (A.deck i k) μ)
    (hmap : ∀ k : ZMod (A.order i), Measure.map (A.deck i k) μ = μ)
    (hpair : ∀ (k : ZMod (A.order i)) (x : A.Model), x ∈ A.domain i →
      ∀ v w : F i, P (A.deck i k x) (R.deck i k x v) (R.deck i k x w) = P x v w)
    (u : A.Model → F i) (f : A.Model → NativeE r)
    (hu : ∀ (k : ZMod (A.order i)) (x : A.Model), x ∈ A.domain i →
      u (A.deck i k x) = R.deck i k x (u x))
    (hintegrable : Integrable (fun x => P x (η.value x • u x) (G x (f x))) μ) :
    (∫ x, P x (u x) (P038CutoffDeckPacket.field A F R η G f x) ∂μ) =
      ∫ x, P x (η.value x • u x) (G x (f x)) ∂μ := by
  have hηu (k : ZMod (A.order i)) (x : A.Model) (hx : x ∈ A.domain i) :
      η.value (A.deck i k x) • u (A.deck i k x) =
        R.deck i k x (η.value x • u x) := by
    rw [η.invariant k x hx, hu k x hx, map_smul]
  have h := integral_average_of_map A AL F R RL i μ P hdom hmeasurable hmap hpair
    (fun x => η.value x • u x) (fun x => G x (f x)) hηu hintegrable
  refine (integral_congr_ae ?_).trans h
  exact Filter.Eventually.of_forall (fun x => by
    dsimp only
    rw [P038CutoffDeckPacket.field_factor A F R η G f x]
    simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul])

end P053.DeckPairingNative

/-! Actual geometric suppliers for the preceding packet identity. -/
namespace P053.DeckActual
universe u v
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets MeasureTheory
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  (A : NativeAtlasData M) (AL : NativeAtlasLaws A)
  (F : A.Chart → Type v)
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
  (B : NativeAdjointData A F) (BL : NativeAdjointLaws A AL F B)
  (g : NativeMetricData A) (i : A.Chart)

section Ordered
variable (q : ℕ)
local notation "O" => (fun j => NativeOrdered A.dimension q (F j))
local notation "R" => (GG29Construction.orderedData A F B q).toNativeLinearTransport
local notation "μ" => DeckPhysicalMeasure.chartMeasure A g i
local notation "Pq" => (fun z => DeckPhysicalPairing.orderedPairingCLM A F g i z q)
variable {K : Set A.Model} (η : P038.Cutoffs.NativeCutoff A i K)
  {r : ℕ}

include AL BL in
/- The original native ordered packet is adjoint in the actual physical
measure. All geometric covariance and change-of-variables inputs are proved
from the supplied native geometry; only the integrability of the literal
pairing and the original section's equivariance remain inputs. -/
theorem ordered_actual_field (G : A.Model → NativeE r →L[ℝ] O i) (u : A.Model → O i) (f : A.Model → NativeE r)
    (hu : ∀ (k : ZMod (A.order i)) (z : A.Model), z ∈ A.domain i →
      u (A.deck i k z) = (R).deck i k z (u z))
    (hint : Integrable (fun z => Pq z (η.value z • u z) (G z (f z))) μ) :
    (∫ z, Pq z (u z) (P038CutoffDeckPacket.field A O R η G f z) ∂μ) =
      ∫ z, Pq z (η.value z • u z) (G z (f z)) ∂μ := by
  exact DeckPairingNative.integral_actual_field_of_map A AL O R
    (GG29Construction.orderedLaws A AL F B BL q) i μ Pq η G
    (DeckPhysicalMeasure.chartMeasure_domain A g i)
    (DeckPhysicalMeasure.deck_aemeasurable A g i)
    (DeckPhysicalMeasure.deck_map_chartMeasure A g i)
    (fun k z hz T U => DeckPhysicalPairing.orderedPairingCLM_deck A F B g i z q k hz T U)
    u f hu hint
end Ordered

section GenuineTarget
local notation "F0" => (fun j => NativeOrdered A.dimension 0 (F j))
local notation "F2" => (fun j => NativeAlternating A.dimension 2 (F j))
local notation "FT" => (fun j => F0 j × F2 j)
local notation "R0" => (GG29Construction.orderedData A F B 0).toNativeLinearTransport
local notation "R2" => (GG29Construction.alternatingData A F B 2).toNativeLinearTransport
local notation "RT" => _root_.P038.NativeProductTransport.transport A F0 F2 R0 R2
local notation "μ" => DeckPhysicalMeasure.chartMeasure A g i
local notation "PT" => (fun z => DeckPhysicalPairing.genuineTargetPairingCLM A F g i z)
variable {K : Set A.Model} (η : P038.Cutoffs.NativeCutoff A i K)
  {r : ℕ}

include AL BL in
/- Genuine scalar/exterior target packet with the exact half-weight on
ordered alternating slots, and the same physical chart measure. -/
theorem genuine_target_actual_field (G : A.Model → NativeE r →L[ℝ] FT i) (u : A.Model → FT i) (f : A.Model → NativeE r)
    (hu : ∀ (k : ZMod (A.order i)) (z : A.Model), z ∈ A.domain i →
      u (A.deck i k z) = (RT).deck i k z (u z))
    (hint : Integrable (fun z => PT z (η.value z • u z) (G z (f z))) μ) :
    (∫ z, PT z (u z) (P038CutoffDeckPacket.field A FT RT η G f z) ∂μ) =
      ∫ z, PT z (η.value z • u z) (G z (f z)) ∂μ := by
  exact DeckPairingNative.integral_actual_field_of_map A AL FT RT
    (_root_.P038.NativeProductTransport.laws A AL F0 F2 R0 R2
      (GG29Construction.orderedLaws A AL F B BL 0)
      (GG29Construction.alternatingLaws A AL F B BL 2)) i μ PT η G
    (DeckPhysicalMeasure.chartMeasure_domain A g i)
    (DeckPhysicalMeasure.deck_aemeasurable A g i)
    (DeckPhysicalMeasure.deck_map_chartMeasure A g i)
    (fun k z hz T U => DeckPhysicalPairing.genuineTargetPairingCLM_deck A F B g i z k hz T U)
    u f hu hint
end GenuineTarget
end P053.DeckActual

#print axioms P053.DeckActual.ordered_actual_field
#print axioms P053.DeckActual.genuine_target_actual_field
