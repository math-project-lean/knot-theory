import P043GlobalSelectedCoefficientReadback

/-! Exact jet reading with abstract original atlas and metric, before the
large same-witness records are substituted. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 160000
open scoped ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalSelectedJetReadback
universe u v

section Native
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  (A : NativeAtlasData M) (g : NativeMetricData A)
  (V : A.Chart→Type v) [∀i,NormedAddCommGroup (V i)]
  [∀i,InnerProductSpace ℝ (V i)]
  (C : ∀i,A.Model→A.Model→L[ℝ]V i→L[ℝ]V i)

theorem original_jet_read {B : NativeAdjointData A V} {q : ℕ}
    {R : NativeOrderedTensorData A V B q}
    (s : NativeCompactCore.Core A (fun i=>NativeOrdered A.dimension q (V i))
      R.toNativeLinearTransport) (a : ℕ) (i : A.Chart) :
    NativeFiniteJets.orderedCovariantTensorJet
      (D01NativeCore.originalCoefficients A g V C) s a i =
      P043NativeTensorAlgebra.jet
        (P043EuclideanMetricPullback.coefficient (m:=A.dimension) (g.tensor i))
        (C i) (s.val i) a := by
  exact P043NativeMultiplierEnergy.orderedCovariantTensorJet_eq_jet
    (D01NativeCore.originalCoefficients A g V C) s a i
end Native

section Pure
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem jet_congr_data {q : ℕ}
    {Gamma Gamma' : E→E→L[ℝ]E→L[ℝ]E}
    {alpha alpha' : E→E→L[ℝ]V→L[ℝ]V}
    {sigma sigma' : E→P026TensorAllSlots.Tensor q E V}
    (hGamma : Gamma=Gamma') (halpha : alpha=alpha') (hsigma : sigma=sigma')
    (a : ℕ) :
    P043NativeTensorAlgebra.jet Gamma alpha sigma a =
      P043NativeTensorAlgebra.jet Gamma' alpha' sigma' a := by
  cases hGamma
  cases halpha
  cases hsigma
  rfl
end Pure

#print axioms original_jet_read
#print axioms jet_congr_data
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalSelectedJetReadback
