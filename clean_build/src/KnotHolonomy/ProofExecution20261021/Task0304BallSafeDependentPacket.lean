import KnotHolonomy.ProofExecution20261021.Task0304BallSafeOriginalSurfacePacket

noncomputable section
open scoped Manifold ContDiff _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000
set_option maxRecDepth 4096
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304BallSafeDependentPacket
open Set Function _root_.Topology _root_.Manifold IsManifold
open KnotHolonomy.Geometry
open SurfaceGenus SurfaceLocalGeometry SurfaceRelativeMorse SurfaceRegularSublevelAtlas
open SurfaceBoundaryAtlas SurfaceOuterCollarField SurfaceOuterCollar
open SurfaceNativeDiskRecognition SurfaceHomology
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface
open KnotHolonomy.Dots.SharedGeometry
open Task0304PhysicalCompactSeifertBundle

/- One actual chosen compact packet. The proof field is the literal given-data
postcondition of the compact producer with only its thirteen existential data
binders supplied. No later homotopy, H1, or atlas property is presumed. -/

abbrev ballSafePacketIF (m : ℕ) (hm : 0 < m) :=
  let SF := physicalPositiveSurface m hm
  let fF := initialRelativeFunction (S := SF.core.carrier)
  let bcF := core_boundary_conditions SF.core
  ↥(Set.Icc (0 : ℝ) (collarWidth fF bcF))

abbrev ballSafePacketIS
    (m : ℕ) (w : ClassicalSliceWitness.{u} (targetKnot m)) :=
  let fS := initialRelativeFunction (S := w.surface.core.carrier)
  let bcS := core_boundary_conditions w.surface.core
  ↥(Set.Icc (0 : ℝ) (collarWidth fS bcS))

abbrev ballSafePacketJointDomain
    (m : ℕ) (hm : 0 < m) (w : ClassicalSliceWitness.{u} (targetKnot m)) :=
  Circle × (ℝ × (ballSafePacketIF m hm × ballSafePacketIS m w))

/-- The original public TYPE with its thirteen Exists data binders supplied.
Every remaining fact is copied from that TYPE; no proof body is used. -/
def ballSafePacketFacts
    (m : ℕ) (hm : 0 < m) (w : ClassicalSliceWitness.{u} (targetKnot m))
    (Kprime : Representative) (v : ProperSliceSurface w.surface Kprime)
    (e : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle)
    (B : Circle → Module.Basis (Fin 4) ℝ KnotHolonomy.Unknotting.SphereChart.E4)
    (U : Set (ballSafePacketJointDomain m hm w)) (delta : ℝ)
    (V Vg : Set (ballSafePacketJointDomain m hm w))
    (kappa tau : ℝ) (c : ℝ → ℝ × ℝ)
    (cF : ℝ → ballSafePacketIF m hm)
    (cS : ℝ → ballSafePacketIS m w) : Prop := by
  exact (
      let SF := physicalPositiveSurface m hm
      let FF := physicalPositiveSeifertSurface m hm
      let fF := initialRelativeFunction (S := SF.core.carrier)
      let bcF := core_boundary_conditions SF.core
      let fS := initialRelativeFunction (S := w.surface.core.carrier)
      let bcS := core_boundary_conditions w.surface.core
      (∀ z : Circle, v.embedding (w.surface.boundary.map (e z)) =
          (OrientedSphereChart.embedding (KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface.finalBoundary m hm z) : KnotHolonomy.Unknotting.SphereChart.E4)) ∧
          (∀ z : Circle,
            let pF := SF.boundary.map z
            let pS := w.surface.boundary.map (e z)
            let WF := normalizedInwardField fF bcF pF
            let WS := normalizedInwardField fS bcS pS
            let N := fderiv ℝ OrientedSphereChart.ambientMap (KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface.finalBoundary m hm z)
              (KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface.positiveUnitNormal m hm (KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface.positiveBoundaryCircle m hm z))
            let T := deriv (fun r : ℝ =>
              OrientedSphereChart.ambientMap (KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface.finalBoundary m hm (z * Circle.exp r))) 0
            let AF := mvfderiv boundaryModel
              (fun p : SF.core.carrier => (FF.embedding p : KnotHolonomy.Unknotting.SphereChart.E4)) pF WF
            let AS := mvfderiv boundaryModel
              (fun p : w.surface.core.carrier => v.embedding p) pS WS
            (B z : Fin 4 → KnotHolonomy.Unknotting.SphereChart.E4) = ![N, T, AF, AS]) ∧
          (∀ i : Fin 4,
            ContMDiff (𝓡 1) 𝓘(ℝ, KnotHolonomy.Unknotting.SphereChart.E4) ∞ (fun z : Circle => B z i)) ∧
          let epsF := collarWidth fF bcF
          let epsS := collarWidth fS bcS
          letI : Fact (0 < epsF) := ⟨(collarWidth_spec fF bcF).1⟩
          letI : Fact (0 < epsS) := ⟨(collarWidth_spec fS bcS).1⟩
          let IF := ↥(Set.Icc (0 : ℝ) epsF)
          let IS := ↥(Set.Icc (0 : ℝ) epsS)
          let zeroF : IF := ⟨0, le_rfl, (collarWidth_spec fF bcF).1.le⟩
          let zeroS : IS := ⟨0, le_rfl, (collarWidth_spec fS bcS).1.le⟩
          let qF : Circle → ↥(boundaryModel.boundary SF.core.carrier) := fun z =>
            ⟨SF.boundary.map z, by
              rw [← SF.boundary.wholeBoundary]
              exact ⟨z, rfl⟩⟩
          let qS : Circle → ↥(boundaryModel.boundary w.surface.core.carrier) := fun z =>
            ⟨w.surface.boundary.map (e z), by
              rw [← w.surface.boundary.wholeBoundary]
              exact ⟨e z, rfl⟩⟩
          let CF : Circle → ℝ → KnotHolonomy.Unknotting.SphereChart.E4 := fun z t =>
            (FF.embedding (curve fF bcF (qF z, t)) : KnotHolonomy.Unknotting.SphereChart.E4)
          let CS : Circle → ℝ → KnotHolonomy.Unknotting.SphereChart.E4 := fun z t =>
            v.embedding (curve fS bcS (qS z, t))
          let q : Circle → KnotHolonomy.Unknotting.SphereChart.E4 := fun z =>
            OrientedSphereChart.ambientMap (KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface.finalBoundary m hm z)
          let N : Circle → KnotHolonomy.Unknotting.SphereChart.E4 := fun z =>
            fderiv ℝ OrientedSphereChart.ambientMap (KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface.finalBoundary m hm z)
              (KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface.positiveUnitNormal m hm (KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface.positiveBoundaryCircle m hm z))
          let AF : Circle → KnotHolonomy.Unknotting.SphereChart.E4 := fun z =>
            let pF := SF.boundary.map z
            mvfderiv boundaryModel (fun p : SF.core.carrier => (FF.embedding p : KnotHolonomy.Unknotting.SphereChart.E4))
              pF (normalizedInwardField fF bcF pF)
          let AS : Circle → KnotHolonomy.Unknotting.SphereChart.E4 := fun z =>
            let pS := w.surface.boundary.map (e z)
            mvfderiv boundaryModel (fun p : w.surface.core.carrier => v.embedding p)
              pS (normalizedInwardField fS bcS pS)
          let J : Circle × (ℝ × (IF × IS)) → KnotHolonomy.Unknotting.SphereChart.E4 := fun a =>
            CF a.1 a.2.2.1.val + CS a.1 a.2.2.2.val - q a.1 + a.2.1 • N a.1
          ContMDiff ((𝓡 1).prod ((𝓘(ℝ)).prod ((𝓡∂ 1).prod (𝓡∂ 1))))
            𝓘(ℝ, KnotHolonomy.Unknotting.SphereChart.E4) ∞ J ∧
          (∀ z : Circle, ∀ tF : IF, J (z, (0, (tF, zeroS))) = CF z tF.val) ∧
          (∀ z : Circle, ∀ tS : IS, J (z, (0, (zeroF, tS))) = CS z tS.val) ∧
          (∀ z : Circle, J (z, (0, (zeroF, zeroS))) = q z) ∧
          (∀ z : Circle,
            HasDerivWithinAt (CF z) (AF z) (Set.Icc 0 epsF) 0 ∧
            HasDerivWithinAt (CS z) (AS z) (Set.Icc 0 epsS) 0) ∧
            IsOpen U ∧ (∀ z : Circle, (z, (0, (zeroF, zeroS))) ∈ U) ∧ Set.InjOn J U ∧
            0 < delta ∧ delta < epsF ∧ delta < epsS ∧
              let Tdelta : Set (Circle × (ℝ × (IF × IS))) :=
                {a | |a.2.1| ≤ delta ∧ a.2.2.1.val ≤ delta ∧ a.2.2.2.val ≤ delta}
              IsCompact Tdelta ∧ Tdelta ⊆ U ∧
                Topology.IsEmbedding (fun a : Tdelta => J a.val) ∧
                let Adelta : Set (Circle × (ℝ × (IF × IS))) :=
                  {a | |a.2.1| < delta ∧ a.2.2.1.val < delta ∧ a.2.2.2.val < delta}
                IsOpen Adelta ∧
                  (∀ z : Circle, (z, (0, (zeroF, zeroS))) ∈ Adelta) ∧
                  Adelta ⊆ Tdelta ∧ Topology.IsEmbedding (fun a : Adelta => J a.val) ∧
                    IsOpen V ∧
                      (∀ z : Circle, (z, (0, (zeroF, zeroS))) ∈ V) ∧
                      V ⊆ Adelta ∧
                      (∀ p ∈ V, Function.Bijective
                        (mfderiv ((𝓡 1).prod ((𝓘(ℝ)).prod ((𝓡∂ 1).prod (𝓡∂ 1))))
                          𝓘(ℝ, KnotHolonomy.Unknotting.SphereChart.E4) J p)) ∧
                      let WF : Set SF.core.carrier := {x | 1 - delta < fF x}
                      let WS : Set w.surface.core.carrier := {x | 1 - delta < fS x}
                      IsOpen Vg ∧
                          (∀ z : Circle, (z, (0, (zeroF, zeroS))) ∈ Vg) ∧
                          Vg ⊆ V ∧
                          (∀ a ∈ Vg, ∀ x : SF.core.carrier,
                            J a = (FF.embedding x : KnotHolonomy.Unknotting.SphereChart.E4) → x ∈ WF) ∧
                          (∀ a ∈ Vg, ∀ x : w.surface.core.carrier,
                            J a = v.embedding x → x ∈ WS) ∧
                          (∀ p ∈ Vg, Function.Bijective
                            (mfderiv ((𝓡 1).prod ((𝓘(ℝ)).prod ((𝓡∂ 1).prod (𝓡∂ 1))))
                              𝓘(ℝ, KnotHolonomy.Unknotting.SphereChart.E4) J p)) ∧
                        0 < kappa ∧ kappa ≤ epsF ∧ kappa ≤ epsS ∧
                        0 < tau ∧ tau < delta ∧ tau < epsF ∧ tau < epsS ∧ tau < kappa ∧
                            ContDiff ℝ ∞ c ∧
                            Function.Injective c ∧
                            (∀ r : ℝ, 0 ≤ (c r).1 ∧ (c r).1 < tau ∧
                              0 ≤ (c r).2 ∧ (c r).2 < tau) ∧
                            (∀ r : ℝ, 0 < (c r).1 + (c r).2) ∧
                            (∀ r : ℝ, r ≤ -1 → (c r).1 = 0) ∧
                            (∀ r : ℝ, 1 ≤ r → (c r).2 = 0) ∧
                            (∀ r : ℝ, deriv c r ≠ 0) ∧
                            (∀ r : ℝ, (c r).1 = 0 ↔ r ≤ -1) ∧
                            (∀ r : ℝ, (c r).2 = 0 ↔ 1 ≤ r) ∧
                            (∀ r : ℝ, -1 < r → 0 < deriv (fun s : ℝ => (c s).1) r) ∧
                            (∀ r : ℝ, r < 1 → deriv (fun s : ℝ => (c s).2) r < 0) ∧
                              (∀ r : ℝ, (cF r).val = (c r).1) ∧
                              (∀ r : ℝ, (cS r).val = (c r).2) ∧
                              (∀ (z : Circle) (r u : ℝ), |u| ≤ tau →
                                (z, (u, (cF r, cS r))) ∈ Vg ∧
                                Function.Bijective
                                  (mfderiv ((𝓡 1).prod
                                    ((𝓘(ℝ)).prod ((𝓡∂ 1).prod (𝓡∂ 1))))
                                    𝓘(ℝ, KnotHolonomy.Unknotting.SphereChart.E4) J (z, (u, (cF r, cS r))))) ∧
                              let H : Circle × ℝ → KnotHolonomy.Unknotting.SphereChart.E4 := fun p =>
                                J (p.1, (0, (cF p.2, cS p.2)))
                              (∀ (z : Circle) (r : ℝ), ‖H (z, r)‖ ≤ 1) ∧
                              (∀ (z : Circle) (r : ℝ), 0 < (cS r).val →
                                ‖H (z, r)‖ < 1) ∧
                              (∀ (z : Circle) (r : ℝ), r < 1 → ‖H (z, r)‖ < 1) ∧
                              (∀ (z : Circle) (r : ℝ), 1 ≤ r → ‖H (z, r)‖ = 1) ∧
                              ContMDiff ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, KnotHolonomy.Unknotting.SphereChart.E4) ∞ H ∧
                              Function.Injective H ∧
                              (∀ p : Circle × ℝ, Function.Injective
                                (mfderiv ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, KnotHolonomy.Unknotting.SphereChart.E4) H p)) ∧
                              letI : Fact ((-1 : ℝ) < 1) := ⟨by norm_num⟩
                              let A := Circle × ↥(Icc (-1 : ℝ) 1)
                              let F : A → KnotHolonomy.Unknotting.SphereChart.E4 := fun p => H (p.1, p.2.val)
                              IsCompact (univ : Set A) ∧
                              ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, KnotHolonomy.Unknotting.SphereChart.E4) ∞ F ∧
                              _root_.Topology.IsEmbedding F ∧
                              (∀ p : A, Function.Injective
                                (mfderiv ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, KnotHolonomy.Unknotting.SphereChart.E4) F p)) ∧
                              let aF := (cF 1).val
                              let aS := (cS (-1)).val
                              let RF : Set SF.core.carrier := {p | fF p ≤ 1 - aF}
                              let RS : Set w.surface.core.carrier := {p | fS p ≤ 1 - aS}
                              let iF : SF.core.carrier → KnotHolonomy.Unknotting.SphereChart.E4 := fun p => (FF.embedding p : KnotHolonomy.Unknotting.SphereChart.E4)
                              let iS : w.surface.core.carrier → KnotHolonomy.Unknotting.SphereChart.E4 := fun p => v.embedding p
                              let K : Set KnotHolonomy.Unknotting.SphereChart.E4 := (iF '' RF ∪ range F) ∪ iS '' RS
                              let Sigma : Type u := ULift.{u} ↥K
                              let iSigma : Sigma → KnotHolonomy.Unknotting.SphereChart.E4 := fun p => p.down.val
                              let jF : ULift.{u} ↥RF → Sigma := fun p =>
                                ULift.up (⟨iF p.down.val,
                                  Or.inl (Or.inl ⟨p.down.val,p.down.property,rfl⟩)⟩ : ↥K)
                              let jS : ↥RS → Sigma := fun p =>
                                ULift.up (⟨iS p.val, Or.inr ⟨p.val,p.property,rfl⟩⟩ : ↥K)
                              let jA : ULift.{u} A → Sigma := fun p =>
                                ULift.up (⟨F p.down, Or.inl (Or.inr ⟨p.down,rfl⟩)⟩ : ↥K)
                              IsCompact K ∧ CompactSpace Sigma ∧
                                _root_.Topology.IsEmbedding iSigma ∧
                                _root_.Topology.IsEmbedding jF ∧
                                _root_.Topology.IsEmbedding jS ∧
                                _root_.Topology.IsEmbedding jA ∧
                                (∀ p, iSigma (jF p) = iF p.down.val) ∧
                                (∀ p, iSigma (jS p) = iS p.val) ∧
                                (∀ p, iSigma (jA p) = F p.down) ∧
                                (∀ p : Sigma, ‖iSigma p‖ ≤ 1)
    : Prop)

attribute [irreducible] ballSafePacketFacts

abbrev BallSafePacketData
    (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (w : ClassicalSliceWitness.{u} (targetKnot m)) :=
  Σ Kprime : Representative,
    ProperSliceSurface w.surface Kprime ×
    (Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle) ×
    (Circle → Module.Basis (Fin 4) ℝ KnotHolonomy.Unknotting.SphereChart.E4) ×
    Set (ballSafePacketJointDomain m hm w) × ℝ ×
    Set (ballSafePacketJointDomain m hm w) ×
    Set (ballSafePacketJointDomain m hm w) × ℝ × ℝ ×
    (ℝ → ℝ × ℝ) × (ℝ → ballSafePacketIF m hm) × (ℝ → ballSafePacketIS m w)

namespace BallSafePacketData

variable {m : ℕ} {hm : 0 < m} {h2 : 2 ≤ m}
  {w : ClassicalSliceWitness.{u} (targetKnot m)}

abbrev Kprime (P : BallSafePacketData m hm h2 w) := P.1
abbrev v (P : BallSafePacketData m hm h2 w) := P.2.1
abbrev e (P : BallSafePacketData m hm h2 w) := P.2.2.1
abbrev B (P : BallSafePacketData m hm h2 w) := P.2.2.2.1
abbrev U (P : BallSafePacketData m hm h2 w) := P.2.2.2.2.1
abbrev delta (P : BallSafePacketData m hm h2 w) := P.2.2.2.2.2.1
abbrev V (P : BallSafePacketData m hm h2 w) := P.2.2.2.2.2.2.1
abbrev Vg (P : BallSafePacketData m hm h2 w) := P.2.2.2.2.2.2.2.1
abbrev kappa (P : BallSafePacketData m hm h2 w) := P.2.2.2.2.2.2.2.2.1
abbrev tau (P : BallSafePacketData m hm h2 w) := P.2.2.2.2.2.2.2.2.2.1
abbrev c (P : BallSafePacketData m hm h2 w) := P.2.2.2.2.2.2.2.2.2.2.1
abbrev cF (P : BallSafePacketData m hm h2 w) := P.2.2.2.2.2.2.2.2.2.2.2.1
abbrev cS (P : BallSafePacketData m hm h2 w) := P.2.2.2.2.2.2.2.2.2.2.2.2

end BallSafePacketData

abbrev BallSafeChosenPacket
    (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (w : ClassicalSliceWitness.{u} (targetKnot m)) :=
  {P : BallSafePacketData m hm h2 w //
    ballSafePacketFacts m hm w P.Kprime P.v P.e P.B P.U P.delta P.V P.Vg
      P.kappa P.tau P.c P.cF P.cS}

namespace BallSafeChosenPacket

variable {m : ℕ} {hm : 0 < m} {h2 : 2 ≤ m}
  {w : ClassicalSliceWitness.{u} (targetKnot m)}

abbrev Kprime (P : BallSafeChosenPacket m hm h2 w) := P.val.Kprime
abbrev v (P : BallSafeChosenPacket m hm h2 w) := P.val.v
abbrev e (P : BallSafeChosenPacket m hm h2 w) := P.val.e
abbrev B (P : BallSafeChosenPacket m hm h2 w) := P.val.B
abbrev U (P : BallSafeChosenPacket m hm h2 w) := P.val.U
abbrev delta (P : BallSafeChosenPacket m hm h2 w) := P.val.delta
abbrev V (P : BallSafeChosenPacket m hm h2 w) := P.val.V
abbrev Vg (P : BallSafeChosenPacket m hm h2 w) := P.val.Vg
abbrev kappa (P : BallSafeChosenPacket m hm h2 w) := P.val.kappa
abbrev tau (P : BallSafeChosenPacket m hm h2 w) := P.val.tau
abbrev c (P : BallSafeChosenPacket m hm h2 w) := P.val.c
abbrev cF (P : BallSafeChosenPacket m hm h2 w) := P.val.cF
abbrev cS (P : BallSafeChosenPacket m hm h2 w) := P.val.cS

theorem facts (P : BallSafeChosenPacket m hm h2 w) :
  ballSafePacketFacts m hm w P.Kprime P.v P.e P.B P.U P.delta P.V P.Vg
    P.kappa P.tau P.c P.cF P.cS := P.property

abbrev SF (P : BallSafeChosenPacket m hm h2 w) :=
  physicalPositiveSurface m hm
abbrev FF (P : BallSafeChosenPacket m hm h2 w) :=
  physicalPositiveSeifertSurface m hm
abbrev fF (P : BallSafeChosenPacket m hm h2 w) :=
  initialRelativeFunction (S := P.SF.core.carrier)
abbrev fS (P : BallSafeChosenPacket m hm h2 w) :=
  initialRelativeFunction (S := w.surface.core.carrier)
abbrev bcF (P : BallSafeChosenPacket m hm h2 w) :=
  core_boundary_conditions P.SF.core
abbrev bcS (P : BallSafeChosenPacket m hm h2 w) :=
  core_boundary_conditions w.surface.core
abbrev epsF (P : BallSafeChosenPacket m hm h2 w) := collarWidth P.fF P.bcF
abbrev epsS (P : BallSafeChosenPacket m hm h2 w) := collarWidth P.fS P.bcS
abbrev IF (P : BallSafeChosenPacket m hm h2 w) := ballSafePacketIF m hm
abbrev IS (P : BallSafeChosenPacket m hm h2 w) := ballSafePacketIS m w
abbrev JointDomain (P : BallSafeChosenPacket m hm h2 w) :=
  ballSafePacketJointDomain m hm w

def zeroF (P : BallSafeChosenPacket m hm h2 w) : P.IF :=
  ⟨0, le_rfl, (collarWidth_spec P.fF P.bcF).1.le⟩
def zeroS (P : BallSafeChosenPacket m hm h2 w) : P.IS :=
  ⟨0, le_rfl, (collarWidth_spec P.fS P.bcS).1.le⟩
def qF (P : BallSafeChosenPacket m hm h2 w) :
    Circle → ↥(boundaryModel.boundary P.SF.core.carrier) := fun z =>
  ⟨P.SF.boundary.map z, by
    rw [← P.SF.boundary.wholeBoundary]
    exact ⟨z, rfl⟩⟩
def qS (P : BallSafeChosenPacket m hm h2 w) :
    Circle → ↥(boundaryModel.boundary w.surface.core.carrier) := fun z =>
  ⟨w.surface.boundary.map (P.e z), by
    rw [← w.surface.boundary.wholeBoundary]
    exact ⟨P.e z, rfl⟩⟩
def CF (P : BallSafeChosenPacket m hm h2 w) :
    Circle → ℝ → KnotHolonomy.Unknotting.SphereChart.E4 := fun z t =>
  (P.FF.embedding (curve P.fF P.bcF (P.qF z, t)) :
    KnotHolonomy.Unknotting.SphereChart.E4)
def CS (P : BallSafeChosenPacket m hm h2 w) :
    Circle → ℝ → KnotHolonomy.Unknotting.SphereChart.E4 := fun z t =>
  P.v.embedding (curve P.fS P.bcS (P.qS z, t))
def q (P : BallSafeChosenPacket m hm h2 w) :
    Circle → KnotHolonomy.Unknotting.SphereChart.E4 := fun z =>
  OrientedSphereChart.ambientMap
    (KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface.finalBoundary m hm z)
def N (P : BallSafeChosenPacket m hm h2 w) :
    Circle → KnotHolonomy.Unknotting.SphereChart.E4 := fun z =>
  fderiv ℝ OrientedSphereChart.ambientMap
    (KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface.finalBoundary m hm z)
    (KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface.positiveUnitNormal m hm
      (KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface.positiveBoundaryCircle m hm z))
def J (P : BallSafeChosenPacket m hm h2 w) :
    P.JointDomain → KnotHolonomy.Unknotting.SphereChart.E4 := fun a =>
  P.CF a.1 a.2.2.1.val + P.CS a.1 a.2.2.2.val - P.q a.1 + a.2.1 • P.N a.1
def Tdelta (P : BallSafeChosenPacket m hm h2 w) : Set P.JointDomain :=
  {a | |a.2.1| ≤ P.delta ∧ a.2.2.1.val ≤ P.delta ∧ a.2.2.2.val ≤ P.delta}
def Adelta (P : BallSafeChosenPacket m hm h2 w) : Set P.JointDomain :=
  {a | |a.2.1| < P.delta ∧ a.2.2.1.val < P.delta ∧ a.2.2.2.val < P.delta}
def WF (P : BallSafeChosenPacket m hm h2 w) : Set P.SF.core.carrier :=
  {x | 1 - P.delta < P.fF x}
def WS (P : BallSafeChosenPacket m hm h2 w) : Set w.surface.core.carrier :=
  {x | 1 - P.delta < P.fS x}
def H (P : BallSafeChosenPacket m hm h2 w) :
    Circle × ℝ → KnotHolonomy.Unknotting.SphereChart.E4 := fun p =>
  P.J (p.1, (0, (P.cF p.2, P.cS p.2)))
abbrev A (P : BallSafeChosenPacket m hm h2 w) :=
  Circle × ↥(Set.Icc (-1 : ℝ) 1)
def F (P : BallSafeChosenPacket m hm h2 w) :
    P.A → KnotHolonomy.Unknotting.SphereChart.E4 := fun p =>
  P.H (p.1, p.2.val)
def aF (P : BallSafeChosenPacket m hm h2 w) : ℝ := (P.cF 1).val
def aS (P : BallSafeChosenPacket m hm h2 w) : ℝ := (P.cS (-1)).val
def RF (P : BallSafeChosenPacket m hm h2 w) : Set P.SF.core.carrier :=
  {p | P.fF p ≤ 1 - P.aF}
def RS (P : BallSafeChosenPacket m hm h2 w) : Set w.surface.core.carrier :=
  {p | P.fS p ≤ 1 - P.aS}
def iF (P : BallSafeChosenPacket m hm h2 w) :
    P.SF.core.carrier → KnotHolonomy.Unknotting.SphereChart.E4 := fun p =>
  (P.FF.embedding p : KnotHolonomy.Unknotting.SphereChart.E4)
def iS (P : BallSafeChosenPacket m hm h2 w) :
    w.surface.core.carrier → KnotHolonomy.Unknotting.SphereChart.E4 := fun p =>
  P.v.embedding p
def K (P : BallSafeChosenPacket m hm h2 w) :
    Set KnotHolonomy.Unknotting.SphereChart.E4 :=
  (P.iF '' P.RF ∪ Set.range P.F) ∪ P.iS '' P.RS
abbrev Sigma (P : BallSafeChosenPacket m hm h2 w) : Type u :=
  ULift.{u} ↥P.K
def iSigma (P : BallSafeChosenPacket m hm h2 w) :
    P.Sigma → KnotHolonomy.Unknotting.SphereChart.E4 := fun p => p.down.val
def jF (P : BallSafeChosenPacket m hm h2 w) :
    ULift.{u} ↥P.RF → P.Sigma := fun p =>
  ULift.up (⟨P.iF p.down.val,
    Or.inl (Or.inl ⟨p.down.val, p.down.property, rfl⟩)⟩ : ↥P.K)
def jS (P : BallSafeChosenPacket m hm h2 w) :
    ↥P.RS → P.Sigma := fun p =>
  ULift.up (⟨P.iS p.val, Or.inr ⟨p.val, p.property, rfl⟩⟩ : ↥P.K)
def jA (P : BallSafeChosenPacket m hm h2 w) :
    ULift.{u} P.A → P.Sigma := fun p =>
  ULift.up (⟨P.F p.down, Or.inl (Or.inr ⟨p.down, rfl⟩)⟩ : ↥P.K)

end BallSafeChosenPacket

/-- A single destruct of the actual original producer into Prop-valued Nonempty. -/
theorem ball_safe_chosen_packet_nonempty
    (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (w : ClassicalSliceWitness.{u} (targetKnot m)) :
    Nonempty (BallSafeChosenPacket m hm h2 w) := by
  classical
  have hPacket :=
    Task0304BallSafeOriginalSurfacePacket.original_slice_ball_safe_compact_surface_packet
      m hm h2 w
  rcases hPacket with ⟨Kprime,v,e,hAlignBundle⟩
  rcases hAlignBundle.2 with ⟨B,hBBundle⟩
  rcases hBBundle.2.2.2.2.2.2.2 with ⟨U,hUBundle⟩
  rcases hUBundle.2.2.2 with ⟨delta,hDeltaBundle⟩
  rcases hDeltaBundle.2.2.2.2.2.2.2.2.2.2 with ⟨V,hVBundle⟩
  rcases hVBundle.2.2.2.2 with ⟨Vg,hVgBundle⟩
  rcases hVgBundle.2.2.2.2.2.2 with ⟨kappa,hKappaBundle⟩
  rcases hKappaBundle.2.2.2 with ⟨tau,hTauBundle⟩
  rcases hTauBundle.2.2.2.2.2 with ⟨c,hCBundle⟩
  rcases hCBundle.2.2.2.2.2.2.2.2.2.2.2 with ⟨cF,cS,hFinalBundle⟩
  refine ⟨⟨⟨Kprime,v,e,B,U,delta,V,Vg,kappa,tau,c,cF,cS⟩, ?_⟩⟩
  change ballSafePacketFacts m hm w Kprime v e B U delta V Vg kappa tau c cF cS
  unfold ballSafePacketFacts
  refine ⟨hAlignBundle.1,?_⟩
  refine ⟨hBBundle.1, hBBundle.2.1, hBBundle.2.2.1, hBBundle.2.2.2.1, hBBundle.2.2.2.2.1, hBBundle.2.2.2.2.2.1, hBBundle.2.2.2.2.2.2.1, ?_⟩
  refine ⟨hUBundle.1, hUBundle.2.1, hUBundle.2.2.1, ?_⟩
  refine ⟨hDeltaBundle.1, hDeltaBundle.2.1, hDeltaBundle.2.2.1, hDeltaBundle.2.2.2.1, hDeltaBundle.2.2.2.2.1, hDeltaBundle.2.2.2.2.2.1, hDeltaBundle.2.2.2.2.2.2.1, hDeltaBundle.2.2.2.2.2.2.2.1, hDeltaBundle.2.2.2.2.2.2.2.2.1, hDeltaBundle.2.2.2.2.2.2.2.2.2.1, ?_⟩
  refine ⟨hVBundle.1, hVBundle.2.1, hVBundle.2.2.1, hVBundle.2.2.2.1, ?_⟩
  refine ⟨hVgBundle.1, hVgBundle.2.1, hVgBundle.2.2.1, hVgBundle.2.2.2.1, hVgBundle.2.2.2.2.1, hVgBundle.2.2.2.2.2.1, ?_⟩
  refine ⟨hKappaBundle.1, hKappaBundle.2.1, hKappaBundle.2.2.1, ?_⟩
  refine ⟨hTauBundle.1, hTauBundle.2.1, hTauBundle.2.2.1, hTauBundle.2.2.2.1, hTauBundle.2.2.2.2.1, ?_⟩
  refine ⟨hCBundle.1, hCBundle.2.1, hCBundle.2.2.1, hCBundle.2.2.2.1, hCBundle.2.2.2.2.1, hCBundle.2.2.2.2.2.1, hCBundle.2.2.2.2.2.2.1, hCBundle.2.2.2.2.2.2.2.1, hCBundle.2.2.2.2.2.2.2.2.1, hCBundle.2.2.2.2.2.2.2.2.2.1, hCBundle.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
  exact hFinalBundle

/- One data choice from the already joined Nonempty result. Later consumers take
this one record as input instead of invoking independent existential wrappers. -/
def chosen_ball_safe_packet
    (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (w : ClassicalSliceWitness.{u} (targetKnot m)) :
    BallSafeChosenPacket m hm h2 w :=
  Classical.choice (ball_safe_chosen_packet_nonempty m hm h2 w)

end KnotHolonomy.ProofExecution20261021.Task0304BallSafeDependentPacket
