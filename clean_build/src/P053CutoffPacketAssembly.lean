import GeometryCutoffDeckPacket
import GeometryTargetChartCore

/-! Typed composition of the actual cutoff deck packet with an existing
native packet inverse. Abstracting the large geometric parameters here
keeps kernel comparison of the same transport from expanding its proofs. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 160000
open Set Function
open scoped Topology ContDiff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace P053.CutoffPacketAssembly
open P038NativePacket NativeCompactTestStages
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  (A : NativeAtlasData M) (AL : NativeAtlasLaws A)
  (F : A.Chart → Type v) [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  (R : NativeLinearTransport A F) (RL : GG29Construction.TransportLaws A AL F R)
  (hSmooth : ∀ a : A.Arrow, ContDiffOn ℝ ∞ (R.overlap a) (A.arrowDomain a))
  {i : A.Chart} {K : Set A.Model} (c : P038.Cutoffs.NativeCutoff A i K)
  {r : ℕ} (G : A.Model → NativeE r →L[ℝ] F i) (hG : ContDiffOn ℝ ∞ G (A.domain i))
  (synthesis : compactPackets A F R i c.carrier →ₗ[ℝ] nativeChartStage R i c.carrier)

def source : SchwartzMap A.Model (NativeE r) →ₗ[ℝ] nativeChartStage R i c.carrier :=
  synthesis.comp (P038CutoffDeckPacket.packet A AL F R RL hSmooth c G hG)

theorem source_readback
    (hread : ∀ p, (synthesis p).val.val i = p.val)
    (f : SchwartzMap A.Model (NativeE r)) :
    (source A AL F R RL hSmooth c G hG synthesis f).val.val i =
      average A F R i (fun z => c.value z • G z (f z)) :=
  hread (P038CutoffDeckPacket.packet A AL F R RL hSmooth c G hG f)

#print axioms source
#print axioms source_readback
end P053.CutoffPacketAssembly

namespace P053.ScalarTwoPacketField
universe u v w t
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {X : Type t} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (T : X → W →L[ℝ] V × (E [⋀^Fin 2]→L[ℝ] V))

def packing :
    (ContinuousMultilinearMap ℝ (fun _ : Fin 0 => E) V × (E [⋀^Fin 2]→L[ℝ] V)) ≃L[ℝ]
      (V × (E [⋀^Fin 2]→L[ℝ] V)) :=
  (continuousMultilinearCurryFin0 ℝ E V).toContinuousLinearEquiv.prodCongr
    (ContinuousLinearEquiv.refl ℝ _)

def field (x : X) : W →L[ℝ]
    ContinuousMultilinearMap ℝ (fun _ : Fin 0 => E) V × (E [⋀^Fin 2]→L[ℝ] V) :=
  (packing (E:=E) (V:=V)).symm.toContinuousLinearMap.comp (T x)

theorem field_smooth (U : Set X) (hT : ContDiffOn ℝ ∞ T U) :
    ContDiffOn ℝ ∞ (field T) U := contDiffOn_const.clm_comp hT

theorem field_readback (x : X) (v : W) :
    ((field T x v).1 Fin.elim0,(field T x v).2) = T x v := by
  have hzero : (Fin.elim0 : Fin 0 → E) = 0 := Subsingleton.elim _ _
  rw [hzero]
  exact (packing (E:=E) (V:=V)).apply_symm_apply (T x v)

#print axioms field
#print axioms field_readback
#print axioms field_smooth
end P053.ScalarTwoPacketField
