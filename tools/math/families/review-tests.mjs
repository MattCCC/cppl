// The review filter may omit a candidate, never admit a proof.
import assert from 'node:assert/strict';
import { collectionShape } from './review-shape.mjs';

const types = new Map([['s','@Seq<@Z>'], ['n','@N'], ['i','@N'], ['x','@Z']]);
const size = ['size','s'];
const length = ['==',size,'n'];
function view(assumption, conclusion) {
  return collectionShape({types, statement:['->',assumption,conclusion], goal:conclusion});
}
assert.equal(view(length, ['==','n',size]), null);
assert.equal(view(length, ['==',['+','n',['@N','0']],size]), null);
assert(view(length, ['==',['+','n',['@N','1']],size]));
assert(view(['||',length,['==','n','0']], ['==',size,'n']));
const all = ['forall@N',['<','#bound0','n']];
assert.equal(view(all,['<','i','n']), null);
assert(view(all,['<','x','n']));
assert(view(all,['<','n','i']));
const same = ['forall@N',['forall@N',['<','#bound0','#bound1']]];
assert.equal(view(same,['forall@N',['<','i','#bound0']]), null);
assert(view(same,['forall@N',['<','#bound0','i']]));
