export const states=['PROVEN','TRUSTED','RUNTIME-CHECKED','UNSAFE','UNVERIFIED','UNRESOLVED'];
export const scenarios=[
 ['The kernel accepts evidence of a result bound under stated premises.','PROVEN','The checked evidence establishes this specific claim relative to its trust closure.'],
 ['A library contract is explicitly accepted without a proof of its implementation.','TRUSTED','An explicit assumption is not a checked proof of the library.'],
 ['A refinement validation succeeds for the value just received from the network.','RUNTIME-CHECKED','A dynamic check establishes the fact for this concrete value.'],
 ['An operation crosses an explicitly unsafe region.','UNSAFE','The strongest guarantees are not claimed for this boundary.'],
 ['An ordinary C++ function has no verification claim.','UNVERIFIED','Ordinary compilation does not establish a formal property.'],
 ['A required obligation remains after proof search times out.','UNRESOLVED','Failure to establish the claim does not prove it false.']
];
