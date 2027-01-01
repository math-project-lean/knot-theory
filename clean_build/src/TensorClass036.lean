import SupportedDeck036
import DiagonalZero036
import FlatDualColumn036
import FlatDeckIdentity036
import PhysicalNatural036
import LinearNeutral036
import ConeSlope036
import FilledOne036
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 340000
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false
namespace Knot036.Membrane
open CategoryTheory CategoryTheory.Limits Topology Set Function
open scoped BigOperators
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass KnotHolonomy.Topology.SingularLoopNaturality
open KnotHolonomy.ProofContracts20261013.Classical
open DifferentialGeometry.Topology
open SourceCapBranchedCarrier SourceActualCapNormalCharts
open SourceCapFiniteLocalNormal SourceCapFiniteRepresentativeLocation SourceCapAngularSphereClass
open SourceCapSmallConePair SourceCapSignedGaussPairing001 SourcePinchedMayerNaturality001
open SourceOriginalCircleTorus001 SourceOriginalRationalTorus001
open SourceIntegralChainQInterface001 SourceOriginalClockProduct001
open SourceOriginalCubeFourClass001 SourceOriginalCubeMayerEvaluation001
open SourceOriginalCubeComplexEvaluation001 SourceAmbientLocalToSphereIso001
open SourceOriginalCubeSphereNormalization001 SourceSquarePositiveClockBoundary001
open SourceCapRawChartPair SourceSphereMembraneCycle001

open DG01 DG01.RationalCap CurrentCoefficients SC01 SC36P035
attribute [local implicit_reducible] SC01.OmegaC
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : ℕ)
local notation "n₀" => (p+1:ℕ)
local notation "h₀" => (Nat.succ_pos p)
local notation "Vcc" => (↥(currentH2CObject (CapFilledCarrier x d n₀)))
local notation "T₀" => (show Vcc →ₗ[ℂ] Vcc from MP02.positiveDeckHom x d p)
local notation "Vr" => (fun k : ℕ => (Erel x d n₀ h₀ k : Type))
local notation "Vc" => (fun k : ℕ => (OmegaC x d n₀ h₀ k : Type))
local instance : ∀ k, AddCommGroup (Vr k) := relativeGroups x d n₀ h₀
local instance : ∀ k, Module ℂ (Vr k) := relativeMods x d n₀ h₀
local instance : ∀ k, AddCommGroup (Vc k) := compactGroups x d n₀ h₀
local instance : ∀ k, Module ℂ (Vc k) := compactModules x d n₀ h₀
local instance (k : ℕ) : AddCommGroup ↥(Cycles (V:=Vr) (dRel x d n₀ h₀) k) :=
  (Cycles (V:=Vr) (dRel x d n₀ h₀) k).addCommGroup
local instance (k : ℕ) : Module ℂ ↥(Cycles (V:=Vr) (dRel x d n₀ h₀) k) :=
  (Cycles (V:=Vr) (dRel x d n₀ h₀) k).module
local instance (k : ℕ) : AddCommGroup (HRel x d n₀ h₀ k) := by
  change AddCommGroup (↥(Cycles (V:=Vr) (dRel x d n₀ h₀) k) ⧸ _)
  infer_instance
local instance (k : ℕ) : Module ℂ (HRel x d n₀ h₀ k) := by
  change Module ℂ (↥(Cycles (V:=Vr) (dRel x d n₀ h₀) k) ⧸ _)
  infer_instance
local instance (k : ℕ) : AddCommGroup ↥(Cycles (V:=Vc) (dCompact x d n₀ h₀) k) :=
  (Cycles (V:=Vc) (dCompact x d n₀ h₀) k).addCommGroup
local instance (k : ℕ) : Module ℂ ↥(Cycles (V:=Vc) (dCompact x d n₀ h₀) k) :=
  (Cycles (V:=Vc) (dCompact x d n₀ h₀) k).module
local instance (k : ℕ) : AddCommGroup (Hc x d n₀ h₀ k) := by
  change AddCommGroup (↥(Cycles (V:=Vc) (dCompact x d n₀ h₀) k) ⧸ _)
  infer_instance
local instance (k : ℕ) : Module ℂ (Hc x d n₀ h₀ k) := by
  change Module ℂ (↥(Cycles (V:=Vc) (dCompact x d n₀ h₀) k) ⧸ _)
  infer_instance


open P022Homological
open scoped TensorProduct
local notation "Qch" => AD06.absoluteOrdinary x d n₀ h₀
local notation "Qab" => (↥((Qch).homology 2))
local notation "Qt" => (ℂ ⊗[ℚ] Qab)
local notation "Xt" => TopCat.of (CapFilledCarrier x d n₀)
local notation "Jc" => (show Qt ≃ₗ[ℂ] Vcc from (tensorSingularHomologyIso Xt 2).toLinearEquiv)
local notation "E₁" => (show Qab →ₗ[ℚ] Qab from (HomologicalComplex.homologyMap
  (P029Ordinary.absoluteOrdinaryPositiveChain x d n₀ h₀) 2).hom)
def extendPeriods : (Qab →ₗ[ℚ] ℂ) ≃ₗ[ℂ] (Vcc →ₗ[ℂ] ℂ) :=
  (LinearMap.liftBaseChangeEquiv ℂ).trans ((Jc).arrowCongr (LinearEquiv.refl ℂ ℂ))

theorem extendPeriods_eval (l : Qab →ₗ[ℚ] ℂ) (z : ℂ) (a : Qab) :
    extendPeriods x d p l (Jc (z ⊗ₜ[ℚ] a)) = z * l a := by
  change LinearMap.liftBaseChange ℂ l ((Jc).symm (Jc (z ⊗ₜ[ℚ] a))) = _
  rw [LinearEquiv.symm_apply_apply,LinearMap.liftBaseChange_tmul]
  rfl

theorem read_deck (z : ℂ) (a : Qab) :
    T₀ (Jc (z ⊗ₜ[ℚ] a)) = Jc (z ⊗ₜ[ℚ] E₁ a) := by
  k036_done tensorSingular_naturality_on_classes
    (TopCat.ofHom (MP01Physical.capFilledPositiveDeckMap x d n₀ h₀)) 2 z a

theorem extendPeriods_eigen (l : Qab →ₗ[ℚ] ℂ) (ρ : ℂ) (h : ∀ a, l (E₁ a) = ρ * l a)
    (v : Vcc) : extendPeriods x d p l (T₀ v) = ρ * extendPeriods x d p l v := by
  obtain ⟨a,rfl⟩ := (Jc).surjective v
  induction a using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero,map_zero,mul_zero]
  | tmul z a =>
    rw [read_deck,extendPeriods_eval,extendPeriods_eval,h,mul_left_comm]
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb,mul_add]

theorem first_hom_vanish : Subsingleton ((Qch).homology 1) := by
  k036_done Knot036Filled.originalFilledH1_subsingleton x d n₀ h₀

#print axioms extendPeriods
#print axioms extendPeriods_eval
#print axioms read_deck
#print axioms extendPeriods_eigen
#print axioms first_hom_vanish
end Knot036.Membrane
end
