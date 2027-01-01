import P053GenuineTargetPairing
import GeometryTargetChartCore

/-! Evaluation of an original genuine target core in one metric fibre.
The scalar and alternating coefficients are unchanged. The pointwise
normalization identity is used only after it has been proved by the
actual I06 frame and its inverse. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000
open Set Function
open scoped Topology InnerProductSpace
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets
namespace P053.NativeTargetCorePairing
universe u v w
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  (A : NativeAtlasData M) (V : A.Chart → Type v)
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  (B : NativeAdjointData A V) (g : NativeMetricData A) (H : NativeHodgeTwoData A V)
  (R0 : NativeOrderedTensorData A V B 0) (Ra : NativeAlternatingTensorData A V B 2)
  (i : A.Chart) (z : A.domain i)

def point (a : ActualNativeCores.Target A V B Ra H R0) :
    NativeChartLocalization.genuineTargetFibre H g B i z :=
  (a.1.val i z 0,⟨a.2.val.val i z,a.2.property i z z.property⟩)

theorem read_point (a : ActualNativeCores.Target A V B Ra H R0) :
    GenuineTargetPairing.read A V B g H i z (point A V B g H R0 Ra i z a) =
      (a.1.val i z,a.2.val.val i z) := by
  apply Prod.ext
  · exact (continuousMultilinearCurryFin0 ℝ A.Model (V i)).symm_apply_apply _
  · rfl

variable {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem scaled_pairing
    (physical : (V i × NativeAlternating A.dimension 2 (V i)) →L[ℝ] E)
    (inverse : E →L[ℝ] (NativeOrdered A.dimension 0 (V i) × NativeAlternating A.dimension 2 (V i)))
    (hpair : ∀ (p : NativeChartLocalization.genuineTargetFibre H g B i z) (w : E),
      DeckPhysicalMeasure.density A g i z *
        DeckPhysicalPairing.genuineTargetPairingCLM A V g i z
          (GenuineTargetPairing.read A V B g H i z p) (inverse w) =
        inner ℝ (physical (p.1,p.2.val)) w)
    (a : ActualNativeCores.Target A V B Ra H R0) (r : ℝ) (w : E) :
    DeckPhysicalMeasure.density A g i z *
      DeckPhysicalPairing.genuineTargetPairingCLM A V g i z
        (r • (a.1.val i z,a.2.val.val i z)) (inverse w) =
      inner ℝ (r • physical (a.1.val i z 0,a.2.val.val i z)) w := by
  let p := point A V B g H R0 Ra i z a
  have h := hpair (r • p) w
  have hr := (GenuineTargetPairing.read A V B g H i z).map_smul r p
  have hp := read_point A V B g H R0 Ra i z a
  change GenuineTargetPairing.read A V B g H i z p = _ at hp
  rw [hr,hp] at h
  have hv : ((r • p).1,(r • p).2.val) = r • (a.1.val i z 0,a.2.val.val i z) := rfl
  exact h.trans (congrArg (fun v : E => inner ℝ v w)
    ((congrArg physical hv).trans (physical.map_smul r (a.1.val i z 0,a.2.val.val i z))))

#print axioms read_point
#print axioms scaled_pairing
end P053.NativeTargetCorePairing
