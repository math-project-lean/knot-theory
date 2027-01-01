import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26CanonicalFibre
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26CanonicalFibre
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint ASDGeometry EndpointIndexContracts
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open GG16 GG17 GG26 GG21Production GG21ActualRootReadout GG21PositiveAxisPoint GG21WithinPacket
universe u
variable {E0 : Type u} [NormedAddCommGroup E0] [InnerProductSpace ℂ E0]
  [FiniteDimensional ℂ E0] [CompleteSpace E0]
/-- The literal commutator remains in the SAME original traceless skew-Hermitian
endomorphism submodule. No replacement su(2) carrier or norm is introduced. -/
theorem originalFibre_commutator_mem (a b : AdjointFiber E0) :
    (AdjointFiber.toEnd E0 a).comp (AdjointFiber.toEnd E0 b) -
      (AdjointFiber.toEnd E0 b).comp (AdjointFiber.toEnd E0 a) ∈
      AdjointFiber E0 := by
  constructor
  · have ha := a.property.1
    have hb := b.property.1
    change ContinuousLinearMap.adjoint (AdjointFiber.toEnd E0 a) = -(AdjointFiber.toEnd E0 a) at ha
    change ContinuousLinearMap.adjoint (AdjointFiber.toEnd E0 b) = -(AdjointFiber.toEnd E0 b) at hb
    change ContinuousLinearMap.adjoint
      ((AdjointFiber.toEnd E0 a).comp (AdjointFiber.toEnd E0 b) -
        (AdjointFiber.toEnd E0 b).comp (AdjointFiber.toEnd E0 a)) = _
    simp only [map_sub,ContinuousLinearMap.adjoint_comp,ha,hb,
      ContinuousLinearMap.neg_comp,ContinuousLinearMap.comp_neg,neg_neg,neg_sub]
  · change FrobeniusEnd.trace E0
      ((AdjointFiber.toEnd E0 a).comp (AdjointFiber.toEnd E0 b) -
        (AdjointFiber.toEnd E0 b).comp (AdjointFiber.toEnd E0 a)) = 0
    rw [map_sub]
    change (LinearMap.trace ℂ E0)
        ((AdjointFiber.toEnd E0 a).toLinearMap * (AdjointFiber.toEnd E0 b).toLinearMap) -
      (LinearMap.trace ℂ E0)
        ((AdjointFiber.toEnd E0 b).toLinearMap * (AdjointFiber.toEnd E0 a).toLinearMap) = 0
    rw [LinearMap.trace_mul_comm]
    exact sub_self _

def originalFibreBracket (a b : AdjointFiber E0) : AdjointFiber E0 :=
  ⟨(AdjointFiber.toEnd E0 a).comp (AdjointFiber.toEnd E0 b) -
    (AdjointFiber.toEnd E0 b).comp (AdjointFiber.toEnd E0 a),
    originalFibre_commutator_mem a b⟩

theorem originalFibreBracket_toEnd (a b : AdjointFiber E0) :
    AdjointFiber.toEnd E0 (originalFibreBracket a b) =
    (AdjointFiber.toEnd E0 a).comp (AdjointFiber.toEnd E0 b) -
      (AdjointFiber.toEnd E0 b).comp (AdjointFiber.toEnd E0 a) := rfl


variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)

theorem originalChart_bracket (p : Completion.Surface d)
    (z : OffAxisSource (G:=S.completion) nu (S.atlas.charts p).chart)
    (a b : Fiber S.bundle (coverPoint nu (S.atlas.charts p).chart z)) :
    (S.atlas.charts p).fiberIsometry z (originalFibreBracket a b)=
      actualModelBracket ((S.atlas.charts p).fiberIsometry z a)
        ((S.atlas.charts p).fiberIsometry z b) := by
  apply Subtype.ext
  change AdjointFiber.toEnd SU2Model ((S.atlas.charts p).fiberIsometry z (originalFibreBracket a b)) =
    AdjointFiber.toEnd SU2Model (actualModelBracket ((S.atlas.charts p).fiberIsometry z a) ((S.atlas.charts p).fiberIsometry z b))
  rw [(S.atlas.charts p).frame_conjugation,actualModelBracket_toEnd,
    (S.atlas.charts p).frame_conjugation,(S.atlas.charts p).frame_conjugation]
  apply ContinuousLinearMap.ext
  intro x
  simp [conjugateInFrame,originalFibreBracket_toEnd]

theorem initialFrame_chart (a : AdjointModel) :
    (S.atlas.charts (positiveAxisSurface (d:=d) anchor)).fiberIsometry
      (packet S hS hAb anchor).start (initialFrame S hS hAb anchor a)=
    GG17FrameInput.actualFrame S hS hAb (positiveAxisSurface (d:=d) anchor)
      (positiveAxisPoint S anchor) (positiveAxisPoint_strictTail S anchor)
      (packet S hS hAb anchor).start.val ((packet S hS hAb anchor).lift_domain 0) a := by
  exact ((S.atlas.charts (positiveAxisSurface (d:=d) anchor)).fiberIsometry
    (packet S hS hAb anchor).start).apply_symm_apply _

theorem initialFrame_bracket (a b : AdjointModel) :
    initialFrame S hS hAb anchor (actualModelBracket a b)=
      originalFibreBracket (initialFrame S hS hAb anchor a) (initialFrame S hS hAb anchor b) := by
  let D := packet S hS hAb anchor
  apply ((S.atlas.charts (positiveAxisSurface (d:=d) anchor)).fiberIsometry D.start).injective
  rw [originalChart_bracket]
  rw [initialFrame_chart,initialFrame_chart,initialFrame_chart]
  exact (GG16Data.ofActual S hS hAb (positiveAxisSurface (d:=d) anchor)
    (positiveAxisPoint S anchor) (positiveAxisPoint_strictTail S anchor)).bracket D.start.val (D.lift_domain 0) a b

theorem initialFrame_inverse_bracket (a b : V S hS hAb anchor) :
    (initialFrame S hS hAb anchor).symm (originalFibreBracket a b)=
      actualModelBracket ((initialFrame S hS hAb anchor).symm a) ((initialFrame S hS hAb anchor).symm b) := by
  apply (initialFrame S hS hAb anchor).injective
  rw [LinearIsometryEquiv.apply_symm_apply,initialFrame_bracket,
    LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply]

theorem rho_bracket (k : ZMod nu) (a b : V S hS hAb anchor) :
    rho S hS hAb anchor k (originalFibreBracket a b)=
      originalFibreBracket (rho S hS hAb anchor k a) (rho S hS hAb anchor k b) := by
  apply (initialFrame S hS hAb anchor).symm.injective
  rw [rho_readback,initialFrame_inverse_bracket,initialFrame_inverse_bracket,
    rho_readback,rho_readback,originalFiniteIsometry_bracket]

/-- Intrinsic original rank-three orientation form from the actual metric
and actual endomorphism commutator. The retained factor is exactly 1/2. -/
def fibreVolume (a b c : V S hS hAb anchor) : ℝ :=
  (1/2:ℝ)*inner ℝ (originalFibreBracket a b) c

theorem initialFrame_volume (a b c : AdjointModel) :
    fibreVolume S hS hAb anchor (initialFrame S hS hAb anchor a)
      (initialFrame S hS hAb anchor b) (initialFrame S hS hAb anchor c)=originalNativeVolume a b c := by
  rw [fibreVolume,←initialFrame_bracket,(initialFrame S hS hAb anchor).inner_map_map,originalNative_bracket_volume]
  ring

theorem rho_volume (k : ZMod nu) (a b c : V S hS hAb anchor) :
    fibreVolume S hS hAb anchor (rho S hS hAb anchor k a)
      (rho S hS hAb anchor k b) (rho S hS hAb anchor k c)=fibreVolume S hS hAb anchor a b c := by
  rw [fibreVolume,←rho_bracket,rho_metric]
  rfl
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26CanonicalFibre
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26CanonicalFibre.initialFrame_bracket
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26CanonicalFibre.rho_bracket
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26CanonicalFibre.initialFrame_volume
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26CanonicalFibre.rho_volume
