-- This file was changed from its original, see THIRD_PARTY.md.
module
public import AndersonAC.S45.EndpointAssembly
public import AndersonAC.S45.FormDualityProof
@[expose] public section


/-! Unconditional `ordinary_sweep_endpoint`: the last input, `schur_dual_transport`, is
proved in `FormDualityProof` (continuing). -/

namespace AndersonAC.AgentS45

theorem schurDualTransport_holds : SchurDualTransportStmt :=
  fun P _ _ => @schur_dual_transport_proof P _ _

theorem ordinary_sweep_endpoint_proof :
    type_of% (ordinary_sweep_endpoint_of_dual schurDualTransport_holds) :=
  ordinary_sweep_endpoint_of_dual schurDualTransport_holds

end AndersonAC.AgentS45
